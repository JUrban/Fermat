(* ========================================================================= *)
(* THE SUPERSINGULAR j-INVARIANTS AS THE ZERO SET OF THE HASSE PRODUCT, AND  *)
(* THE SUBSTITUTION q -> q^l.                                                *)
(*                                                                           *)
(* Over an algebraically closed field k of prime characteristic q, with      *)
(* Delta = laurent_ofint k (X * modular_etaunit) and j = modular_jq k in     *)
(* k((q)), and H(x) = the product over the supersingular j-invariants a of   *)
(* (x - a)^(n a):                                                            *)
(*  - MODULAR_DELTA_JQ_PRODUCT_ALL_PRIMES: for every prime q there are       *)
(*    exponents n a > 0 with Delta^(q-1) H(j) = 1 (for q >= 5 this is        *)
(*    MODULAR_DELTA_JQ_PRODUCT; for q = 2, 3 it is j Delta = 1 and the one   *)
(*    supersingular value 0);                                                *)
(*  - MODULAR_DELTA_JQ_PRODUCT_QEXPAND, MODULAR_HASSE_PRODUCT_QEXPAND: the   *)
(*    substitution q -> q^l is a ring homomorphism that fixes the constants, *)
(*    so H(j(q^l)) = H(j) (Delta / Delta(q^l))^(q-1);                        *)
(*  - CURVE_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF and, for the function      *)
(*    field of X_0(M), X0_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF: for a prime *)
(*    l other than q, at a place y of degree 1 of a function field inside    *)
(*    k((q)) with j in y: j(q^l) lies in y, and the value of j at y is       *)
(*    supersingular exactly when the value of j(q^l) is. The unit            *)
(*    Delta / Delta(q^l) and its inverse are integral over k[j]              *)
(*    (ISINTEGRAL_ADJOIN_JQ_MODULAR_DELTA_QUOTIENT), so their (q-1)-th       *)
(*    powers lie in y, and H(j(q^l)) and H(j) are multiples of each other    *)
(*    in y: their values vanish together.                                    *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*  - EC_SSJSET_SMALL_CHAR: in characteristic 2 and 3 the only supersingular *)
(*    j-invariant is 0;                                                      *)
(*  - LAURENT_SUBFIELD_PLACE_FIELD_EXTENSION,                                *)
(*    LAURENT_SUBFIELD_PLACE_MEM_OF_INTEGRAL_ADJOIN,                         *)
(*    X0_PLACE_MEM_OF_INTEGRAL_ADJOIN: a subfield of k((q)) with a place     *)
(*    over k is an extension of k, and the place holds every element         *)
(*    integral over k[a] when it holds a;                                    *)
(*  - RING_HOMOMORPHISM_SUBRING_PRODUCT_POW: a homomorphism defined on a     *)
(*    subring applied to a product of powers taken in the ambient ring;      *)
(*  - INTEGRAL_DOMAIN_PRODUCT_POW_SUB_EQ_0: the zero set of a product of     *)
(*    positive powers of the (c - a).                                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

let mg_ss_hasse_saved_tie = !type_invention_error;;
(* The needs lines. The lines with priorities, and the lines for two files   *)
(* that FLT/modcurve_ffbar.ml needs (FLT/curveabelthm.ml and                 *)
(* FLT/curvepic0finite.ml), put the files into numeral priorities under      *)
(* which they have been read before. So do the six lines before              *)
(* FLT/modcurve_deltajq.ml, which name files that it needs.                  *)
type_invention_error := false;;
needs "FLT/mg_unit_anyfield.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/localfield_topology.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/padics_state.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_tateorigin.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalrep.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/ecautstab.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_deltajq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssjsmall.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := true;;

let mg_ss_hasse_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE HASSE PRODUCT FOR ALL PRIMES.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In characteristic 2 and 3 the only supersingular j-invariant is 0         *)
(* (EC_SSJSET_CHAR2_EQ_0, EC_SSJSET_CHAR3_EQ_0, EC_SSJSET_ZERO_SMALL_CHAR).  *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_SMALL_CHAR = prove
 (`!(k:A ring) q.
        algebraically_closed_field k /\ prime q /\ q < 5 /\ ring_char k = q
        ==> ec_ssjset q k = {ring_0 k}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC `q:num` PRIME_LT_5_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `a:A` THEN EQ_TAC THEN
  (DISCH_TAC THEN
   FIRST [MATCH_MP_TAC EC_SSJSET_CHAR2_EQ_0 THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC EC_SSJSET_POW_QSQ THEN ASM_REWRITE_TAC[] THEN NO_TAC;
          MATCH_MP_TAC EC_SSJSET_CHAR3_EQ_0 THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC EC_SSJSET_POW_QSQ THEN ASM_REWRITE_TAC[] THEN NO_TAC;
          FIRST_X_ASSUM SUBST1_TAC THEN
          MATCH_MP_TAC EC_SSJSET_ZERO_SMALL_CHAR THEN
          ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The supersingular set as the zero set of the Hasse product, for all       *)
(* primes q: positive exponents n a on the supersingular j-invariants with   *)
(* Delta^(q-1) times the product of the (j - a)^(n a) equal to 1. For        *)
(* 5 <= q the exponents are 12 DIV ec_jwidth k a (MODULAR_DELTA_JQ_PRODUCT); *)
(* for q = 2, 3 the set is {0}, the exponent is q - 1 and j Delta = 1        *)
(* (SB_JQ_DELTA_SMALL).                                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_JQ_PRODUCT_ALL_PRIMES = prove
 (`!(k:A ring) q.
        algebraically_closed_field k /\ prime q /\ ring_char k = q
        ==> ?n. (!a. a IN ec_ssjset q k ==> 0 < n a) /\
                ring_mul (laurent_field k)
                 (ring_pow (laurent_field k)
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit))
                   (q - 1))
                 (ring_product (laurent_field k) (ec_ssjset q k)
                   (\a. ring_pow (laurent_field k)
                         (ring_sub (laurent_field k) (modular_jq k)
                           (laurent_const k a))
                         (n a))) =
                ring_1(laurent_field k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `5 <= q` THENL
   [EXISTS_TAC `\a:A. 12 DIV ec_jwidth (k:A ring) a` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_jwidth] THEN
      REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC MODULAR_DELTA_JQ_PRODUCT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `q < 5` ASSUME_TAC THENL
   [UNDISCH_TAC `~(5 <= q)` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] EC_SSJSET_SMALL_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `\a:A. q - 1` THEN REWRITE_TAC[IN_SING] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `prime q` THEN
    DISCH_THEN(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[RING_PRODUCT_SING; MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; MODULAR_JQ; RING_POW] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; MODULAR_JQ; LAURENT_OFINT_COEFF] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
     (laurent_ofint k
       (ring_mul (powser_ring integer_ring {0})
         (poly_var integer_ring 0) modular_etaunit))
     (modular_jq (k:A ring)) =
    ring_1(laurent_field k)`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `k:A ring` SB_JQ_DELTA_SMALL) THEN
    MP_TAC(SPEC `q:num` PRIME_LT_5_CASES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_OFINT_COEFF];
    REWRITE_TAC[RING_POW_ONE]]);;

(* ========================================================================= *)
(* THE SUBSTITUTION q -> q^l ON THE HASSE PRODUCT.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For any exponents n with Delta^(q-1) H(j) = 1 and any l not 0:            *)
(* H(j(q^l)) = H(j) (Delta / Delta(q^l))^(q-1). The substitution is a ring   *)
(* homomorphism of k((q)) that fixes the constants, so it carries the        *)
(* identity to Delta(q^l)^(q-1) H(j(q^l)) = 1.                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_JQ_PRODUCT_QEXPAND =
  let fl = prove
   (`!(r:A ring) a b v w.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        v IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r a w = ring_1 r /\ ring_mul r b v = ring_1 r
        ==> v = ring_mul r w (ring_mul r a (ring_inv r b))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv r (b:A) = v` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul r (ring_mul r a w) (v:A)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r a w) v =
        ring_mul r w (ring_mul r a (v:A))`) THEN
      ASM_REWRITE_TAC[]]) in
  prove
 (`!(k:A ring) q l (n:A->num).
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(l = 0) /\
        ring_mul (laurent_field k)
         (ring_pow (laurent_field k)
           (laurent_ofint k
             (ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) modular_etaunit))
           (q - 1))
         (ring_product (laurent_field k) (ec_ssjset q k)
           (\a. ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) (modular_jq k)
                   (laurent_const k a))
                 (n a))) =
        ring_1(laurent_field k)
        ==> ring_product (laurent_field k) (ec_ssjset q k)
             (\a. ring_pow (laurent_field k)
                   (ring_sub (laurent_field k)
                     (laurent_qexpand k l (modular_jq k))
                     (laurent_const k a))
                   (n a)) =
            ring_mul (laurent_field k)
             (ring_product (laurent_field k) (ec_ssjset q k)
               (\a. ring_pow (laurent_field k)
                     (ring_sub (laurent_field k) (modular_jq k)
                       (laurent_const k a))
                     (n a)))
             (ring_pow (laurent_field k)
               (ring_mul (laurent_field k)
                 (laurent_ofint k
                   (ring_mul (powser_ring integer_ring {0})
                     (poly_var integer_ring 0) modular_etaunit))
                 (ring_inv (laurent_field k)
                   (laurent_qexpand k l
                     (laurent_ofint k
                       (ring_mul (powser_ring integer_ring {0})
                         (poly_var integer_ring 0) modular_etaunit)))))
               (q - 1))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pq ch l0 rel" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hom") THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `FINITE(ec_ssjset q (k:A ring)) /\
    (!a. a IN ec_ssjset q k ==> a IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_EC_SSJSET]];
    ALL_TAC] THEN
  (* the substitution maps the product at j to the product at j(q^l)         *)
  SUBGOAL_THEN
   `laurent_qexpand k l
     (ring_product (laurent_field k) (ec_ssjset q k)
       (\a:A. ring_pow (laurent_field k)
               (ring_sub (laurent_field k) (modular_jq k)
                 (laurent_const k a))
               (n a))) =
    ring_product (laurent_field k) (ec_ssjset q k)
     (\a:A. ring_pow (laurent_field k)
             (ring_sub (laurent_field k)
               (laurent_qexpand k l (modular_jq k))
               (laurent_const k a))
             (n a))`
  MP_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
      `laurent_qexpand (k:A ring) l`; `ec_ssjset q (k:A ring)`;
      `\a:A. ring_sub (laurent_field k) (modular_jq k) (laurent_const k a)`;
      `n:A->num`] RING_HOMOMORPHISM_PRODUCT_POW)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_SUB THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(a:A) IN ring_carrier k /\
      laurent_const k a IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  (* Delta, the two products and their memberships                           *)
  SUBGOAL_THEN
   `laurent_ofint (k:A ring)
     (ring_mul (powser_ring integer_ring {0})
       (poly_var integer_ring 0) modular_etaunit) IN
    ring_carrier(laurent_field k)`
  MP_TAC THENL [ASM_SIMP_TAC[LAURENT_OFINT_COEFF]; ALL_TAC] THEN
  ABBREV_TAC
   `d = laurent_ofint (k:A ring)
         (ring_mul (powser_ring integer_ring {0})
           (poly_var integer_ring 0) modular_etaunit)` THEN
  ABBREV_TAC
   `hj = ring_product (laurent_field k) (ec_ssjset q k)
         (\a:A. ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) (modular_jq k)
                   (laurent_const k a))
                 (n a))` THEN
  ABBREV_TAC
   `hl = ring_product (laurent_field k) (ec_ssjset q k)
         (\a:A. ring_pow (laurent_field k)
                 (ring_sub (laurent_field k)
                   (laurent_qexpand k l (modular_jq k))
                   (laurent_const k a))
                 (n a))` THEN
  SUBGOAL_THEN
   `hj IN ring_carrier(laurent_field (k:A ring)) /\
    hl IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["hj"; "hl"] THEN REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k l d IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  (* the image of the identity under the substitution                        *)
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
     (ring_pow (laurent_field k) (laurent_qexpand k l d) (q - 1)) hl =
    ring_1(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REMOVE_THEN "rel" (MP_TAC o AP_TERM `laurent_qexpand (k:A ring) l`) THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_POW]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
  MATCH_MP_TAC fl THEN ASM_SIMP_TAC[RING_POW]);;

(* ========================================================================= *)
(* PLACES OF A FUNCTION FIELD INSIDE k((q)).                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subfield of k((q)) that has a place over k (along the constants) is a   *)
(* field extension of k: the place holds the constants.                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_SUBFIELD_PLACE_FIELD_EXTENSION = prove
 (`!(k:A ring) t w.
     field k /\
     curve_place (k,subfield_generated (laurent_field k) t)
                 (laurent_const k) w
     ==> field_extension (k,subfield_generated (laurent_field k) t)
                         (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(subfield_generated (laurent_field (k:A ring)) t)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FIELD_EXTENSION_INTO_INTERMEDIATE THEN
  EXISTS_TAC `laurent_field (k:A ring)` THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[LAURENT_CONST; TRIVIAL_RING_10; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* A place w of a subfield of k((q)) that holds a holds every element of     *)
(* the subfield that is integral over k[a] (the companion of                 *)
(* CURVE_ORD_EQ_0_OF_INTEGRAL_ADJOIN_JQ: CURVE_PLACE_INTEGRAL_ADJOIN after   *)
(* the change of the ambient field, INTEGRAL_ELEMENT_ADJOIN_SUBFIELD).       *)
(* ------------------------------------------------------------------------- *)

let LAURENT_SUBFIELD_PLACE_MEM_OF_INTEGRAL_ADJOIN = prove
 (`!(k:A ring) t a w x.
     field k /\
     curve_place (k,subfield_generated (laurent_field k) t)
                 (laurent_const k) w /\
     a IN w /\
     x IN ring_carrier(subfield_generated (laurent_field k) t) /\
     integral_element
      (subring_generated (laurent_field k)
        (a INSERT IMAGE (laurent_const k) (ring_carrier k)),
       laurent_field k) I x
     ==> x IN w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   LAURENT_SUBFIELD_PLACE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(subfield_generated (laurent_field (k:A ring)) t) /\
    (a:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(subfield_generated (laurent_field k) t)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `a:((1->num)->A)#((1->num)->A)->bool`;
    `x:((1->num)->A)#((1->num)->A)->bool`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
    `laurent_const (k:A ring)`;
    `ring_carrier(subfield_generated (laurent_field (k:A ring)) t)`;
    `a:((1->num)->A)#((1->num)->A)->bool`]
    INTEGRAL_ELEMENT_ADJOIN_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
               SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same at the function field of X_0(M).                                 *)
(* ------------------------------------------------------------------------- *)

let X0_PLACE_MEM_OF_INTEGRAL_ADJOIN = prove
 (`!(k:A ring) M y a x.
     field k /\
     curve_place (k,x0_function_field k M) (laurent_const k) y /\
     a IN y /\
     x IN ring_carrier(x0_function_field k M) /\
     integral_element
      (subring_generated (laurent_field k)
        (a INSERT IMAGE (laurent_const k) (ring_carrier k)),
       laurent_field k) I x
     ==> x IN y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x0_function_field] THEN
  MATCH_ACCEPT_TAC LAURENT_SUBFIELD_PLACE_MEM_OF_INTEGRAL_ADJOIN);;

(* ========================================================================= *)
(* TWO LEMMAS ON PRODUCTS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism f defined on a subring s of r, applied to a product   *)
(* of powers of elements of s taken in r: the product lies in s and f        *)
(* carries it to the product of the powers of the images.                    *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUBRING_PRODUCT_POW = prove
 (`!(r:A ring) (r':B ring) s (f:A->B) t (x:K->A) (n:K->num).
        s subring_of r /\ ring_homomorphism(subring_generated r s,r') f /\
        FINITE t /\ (!i. i IN t ==> x i IN s)
        ==> ring_product r t (\i. ring_pow r (x i) (n i)) IN s /\
            f(ring_product r t (\i. ring_pow r (x i) (n i))) =
            ring_product r' t (\i. ring_pow r' (f(x i)) (n i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`; `t:K->bool`;
    `x:K->A`; `n:K->num`] RING_HOMOMORPHISM_PRODUCT_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED;
               RING_PRODUCT_SUBRING_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> (p <=> p /\ q)`) THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In an integral domain a finite product of positive powers of the          *)
(* (c - a), a in s, is 0 exactly when c lies in s.                           *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_PRODUCT_POW_SUB_EQ_0 = prove
 (`!(k:A ring) s (n:A->num) c.
        integral_domain k /\ FINITE s /\ s SUBSET ring_carrier k /\
        (!a. a IN s ==> 0 < n a) /\ c IN ring_carrier k
        ==> (ring_product k s (\a. ring_pow k (ring_sub k c a) (n a)) =
             ring_0 k <=>
             c IN s)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_SUB_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_SUB_EQ_0;
                 GSYM LT_NZ]]);;

(* ========================================================================= *)
(* THE VALUES OF j AND OF j(q^l) AT A PLACE ARE SUPERSINGULAR TOGETHER.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a place y of degree 1 of a function field inside k((q)) and x in y:    *)
(* the product of the (x - a)^(n a) over the supersingular j-invariants a    *)
(* lies in y, and for positive exponents its value at y is 0 exactly when    *)
(* the value of x is supersingular (the evaluation is a ring homomorphism    *)
(* on y: CURVE_EVAL_RING_HOMOMORPHISM).                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_SSJ_PRODUCT_EQ_0 = prove
 (`!(k:A ring) q t y (n:A->num) x.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        curve_place (k,subfield_generated (laurent_field k) t)
                    (laurent_const k) y /\
        curve_place_degree (k,subfield_generated (laurent_field k) t)
                           (laurent_const k) y = 1 /\
        (!a. a IN ec_ssjset q k ==> 0 < n a) /\ x IN y
        ==> ring_product (laurent_field k) (ec_ssjset q k)
             (\a. ring_pow (laurent_field k)
                   (ring_sub (laurent_field k) x (laurent_const k a))
                   (n a)) IN y /\
            (curve_eval (k,subfield_generated (laurent_field k) t)
                        (laurent_const k) y
              (ring_product (laurent_field k) (ec_ssjset q k)
                (\a. ring_pow (laurent_field k)
                      (ring_sub (laurent_field k) x (laurent_const k a))
                      (n a))) =
             ring_0 k <=>
             curve_eval (k,subfield_generated (laurent_field k) t)
                        (laurent_const k) y x IN
             ec_ssjset q k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pq ch py dy pos xy" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   LAURENT_SUBFIELD_PLACE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  USE_THEN "py" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `FINITE(ec_ssjset q (k:A ring)) /\ ec_ssjset q k SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[];
      SIMP_TAC[SUBSET; IN_EC_SSJSET]];
    ALL_TAC] THEN
  (* y is a subring of k((q)) and the evaluation a homomorphism on it        *)
  SUBGOAL_THEN `y subring_of laurent_field (k:A ring)` (LABEL_TAC "ysl") THENL
   [MATCH_MP_TAC SUBRING_OF_SUBRING_GENERATED_REV THEN
    EXISTS_TAC
     `ring_carrier(subfield_generated (laurent_field (k:A ring)) t)` THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (subfield_generated (laurent_field (k:A ring)) t) y =
    subring_generated (laurent_field k) y`
  (LABEL_TAC "req") THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
     [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_EVAL_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "evh") THEN
  (* the product lies in y and its value is the product of the values        *)
  MP_TAC(BETA_RULE(ISPECL
   [`laurent_field (k:A ring)`; `k:A ring`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `curve_eval (k:A ring,subfield_generated (laurent_field k) t)
                (laurent_const k) y`;
    `ec_ssjset q (k:A ring)`;
    `\a:A. ring_sub (laurent_field k)
            (x:((1->num)->A)#((1->num)->A)->bool) (laurent_const k a)`;
    `n:A->num`] RING_HOMOMORPHISM_SUBRING_PRODUCT_POW)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  (* each factor: the value of x - a is (the value of x) - a                 *)
  SUBGOAL_THEN
   `ring_product k (ec_ssjset q k)
     (\i. ring_pow k
           (curve_eval (k:A ring,subfield_generated (laurent_field k) t)
                       (laurent_const k) y
             (ring_sub (laurent_field k) x (laurent_const k i)))
           (n i)) =
    ring_product k (ec_ssjset q k)
     (\a. ring_pow k
           (ring_sub k
             (curve_eval (k,subfield_generated (laurent_field k) t)
                         (laurent_const k) y x) a)
           (n a))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ laurent_const k a IN y`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "evh" (fun th -> MP_TAC(ISPECL
     [`x:((1->num)->A)#((1->num)->A)->bool`; `laurent_const k (a:A)`]
     (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_PRODUCT_POW_SUB_EQ_0 THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* For a prime l other than the characteristic q, at a place y of degree 1   *)
(* of a subfield of k((q)) that holds j, with j(q^l) in the subfield:        *)
(* j(q^l) lies in y, and the value of j at y is supersingular exactly when   *)
(* the value of j(q^l) is. With W the (q-1)-th power of the unit             *)
(* Delta / Delta(q^l): H(j(q^l)) = H(j) W and H(j) = H(j(q^l)) / W, and W    *)
(* and 1 / W lie in y (they are integral over k[j]), so the values of the    *)
(* two products at y vanish together.                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF =
  let fld = prove
   (`!(r:A ring) hj hl w.
        field r /\ hj IN ring_carrier r /\ hl IN ring_carrier r /\
        w IN ring_carrier r /\ ~(hj = ring_0 r) /\ ~(w = ring_0 r) /\
        ring_mul r hj w = hl
        ==> ring_mul r (ring_inv r hj) hl = w /\
            ring_mul r hl (ring_inv r w) = hj`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                   RING_MUL_RID]]) in
  prove
 (`!(k:A ring) q l t y.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        prime l /\ ~(l = q) /\
        curve_place (k,subfield_generated (laurent_field k) t)
                    (laurent_const k) y /\
        curve_place_degree (k,subfield_generated (laurent_field k) t)
                           (laurent_const k) y = 1 /\
        modular_jq k IN y /\
        laurent_qexpand k l (modular_jq k) IN
        ring_carrier(subfield_generated (laurent_field k) t)
        ==> laurent_qexpand k l (modular_jq k) IN y /\
            (curve_eval (k,subfield_generated (laurent_field k) t)
                        (laurent_const k) y (modular_jq k) IN
             ec_ssjset q k <=>
             curve_eval (k,subfield_generated (laurent_field k) t)
                        (laurent_const k) y
                        (laurent_qexpand k l (modular_jq k)) IN
             ec_ssjset q k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pq ch pl lq py dy jy jl" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(ring_of_num (k:A ring) l = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   LAURENT_SUBFIELD_PLACE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  USE_THEN "py" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  (* j(q^l) is integral over k[j], so it lies in y                           *)
  SUBGOAL_THEN `laurent_qexpand k l (modular_jq (k:A ring)) IN y`
  (LABEL_TAC "jly") THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `modular_jq (k:A ring)`]
     LAURENT_SUBFIELD_PLACE_MEM_OF_INTEGRAL_ADJOIN) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `l:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `modular_jq (k:A ring) INSERT
       IMAGE (laurent_const k) (ring_carrier k)`;
      `l:num`; `c:num->num->int`; `m:num`; `1`]
     MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; IN_INSERT; INSERT_SUBSET] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the exponents; the two products lie in y; their values                  *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    MODULAR_DELTA_JQ_PRODUCT_ALL_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "rel"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`; `n:A->num`;
    `laurent_qexpand k l (modular_jq (k:A ring))`]
   CURVE_EVAL_SSJ_PRODUCT_EQ_0) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`; `n:A->num`;
    `modular_jq (k:A ring)`]
   CURVE_EVAL_SSJ_PRODUCT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hjy") (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hly") (SUBST1_TAC o SYM)) THEN
  (* the substitution on the products, and the unit                          *)
  MP_TAC(ISPECL [`k:A ring`; `l:num`]
    ISINTEGRAL_ADJOIN_JQ_MODULAR_DELTA_QUOTIENT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`] MODULAR_DELTA_QUOTIENT_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `l:num`; `n:A->num`]
    MODULAR_DELTA_JQ_PRODUCT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(ring_product (laurent_field k) (ec_ssjset q k)
       (\a:A. ring_pow (laurent_field k)
               (ring_sub (laurent_field k) (modular_jq k)
                 (laurent_const k a))
               (n a)) =
      ring_0(laurent_field k))`
  MP_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "rel" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; LAURENT_OFINT_COEFF] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_mul (laurent_field k)
         (laurent_ofint (k:A ring)
           (ring_mul (powser_ring integer_ring {0})
             (poly_var integer_ring 0) modular_etaunit))
         (ring_inv (laurent_field k)
           (laurent_qexpand k l
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0})
                 (poly_var integer_ring 0) modular_etaunit))))` THEN
  ABBREV_TAC
   `hj = ring_product (laurent_field k) (ec_ssjset q k)
          (\a:A. ring_pow (laurent_field k)
                  (ring_sub (laurent_field k) (modular_jq k)
                    (laurent_const k a))
                  (n a))` THEN
  ABBREV_TAC
   `hl = ring_product (laurent_field k) (ec_ssjset q k)
          (\a:A. ring_pow (laurent_field k)
                  (ring_sub (laurent_field k)
                    (laurent_qexpand k l (modular_jq k))
                    (laurent_const k a))
                  (n a))` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "sub" o SYM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iu") (LABEL_TAC "iv")) THEN
  (* W = u^(q-1): not 0, and W and 1 / W are integral over k[j]              *)
  SUBGOAL_THEN
   `integral_element
     (subring_generated (laurent_field k)
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      laurent_field k) I
     (ring_pow (laurent_field (k:A ring)) u (q - 1)) /\
    integral_element
     (subring_generated (laurent_field k)
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      laurent_field k) I
     (ring_inv (laurent_field k) (ring_pow (laurent_field k) u (q - 1)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV_POW] THEN CONJ_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_POW THEN
    ASM_REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field (k:A ring)) u (q - 1) IN
    ring_carrier(laurent_field k) /\
    ~(ring_pow (laurent_field k) u (q - 1) = ring_0(laurent_field k))`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  REMOVE_THEN "sub" MP_TAC THEN
  SPEC_TAC(`ring_pow (laurent_field (k:A ring)) u (q - 1)`,
           `w:((1->num)->A)#((1->num)->A)->bool`) THEN
  X_GEN_TAC `w:((1->num)->A)#((1->num)->A)->bool` THEN
  DISCH_THEN(LABEL_TAC "sub") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iw") (LABEL_TAC "iwi")) THEN
  (* the two products in the subfield and in k((q)); W = hl / hj             *)
  SUBGOAL_THEN
   `hj IN ring_carrier(subfield_generated (laurent_field (k:A ring)) t) /\
    hl IN ring_carrier(subfield_generated (laurent_field k) t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hj IN ring_carrier(laurent_field (k:A ring)) /\
    hl IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `t:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN
                         ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `hj:((1->num)->A)#((1->num)->A)->bool`;
    `hl:((1->num)->A)#((1->num)->A)->bool`;
    `w:((1->num)->A)#((1->num)->A)->bool`] fld) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "weq") (LABEL_TAC "hjeq")) THEN
  SUBGOAL_THEN
   `w IN ring_carrier(subfield_generated (laurent_field (k:A ring)) t) /\
    ring_inv (laurent_field k) w IN
    ring_carrier(subfield_generated (laurent_field k) t)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "weq" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[SUBRING_SUBFIELD_GENERATED;
                   RING_INV_SUBFIELD_GENERATED_FIELD];
      DISCH_TAC THEN ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `w IN y /\ ring_inv (laurent_field (k:A ring)) w IN y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `modular_jq (k:A ring)`]
     LAURENT_SUBFIELD_PLACE_MEM_OF_INTEGRAL_ADJOIN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the values: each product is the other times an element of y            *)
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hl:((1->num)->A)#((1->num)->A)->bool`;
    `ring_inv (laurent_field (k:A ring)) w`] CURVE_EVAL_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hj:((1->num)->A)#((1->num)->A)->bool`;
    `w:((1->num)->A)#((1->num)->A)->bool`] CURVE_EVAL_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "e1") THEN DISCH_THEN(LABEL_TAC "e2") THEN
  EQ_TAC THEN DISCH_TAC THENL
   [REMOVE_THEN "e2" (K ALL_TAC) THEN REMOVE_THEN "e1" SUBST1_TAC;
    REMOVE_THEN "e1" (K ALL_TAC) THEN REMOVE_THEN "e2" SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The same at the function field of X_0(M) over an algebraically closed     *)
(* field of characteristic q: every place has degree 1                       *)
(* (X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED).                               *)
(* ------------------------------------------------------------------------- *)

let X0_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF = prove
 (`!(k:A ring) q M l y.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(M = 0) /\ prime l /\ ~(l = q) /\
        curve_place (k,x0_function_field k M) (laurent_const k) y /\
        modular_jq k IN y /\
        laurent_qexpand k l (modular_jq k) IN
        ring_carrier(x0_function_field k M)
        ==> laurent_qexpand k l (modular_jq k) IN y /\
            (curve_eval (k,x0_function_field k M) (laurent_const k) y
                        (modular_jq k) IN
             ec_ssjset q k <=>
             curve_eval (k,x0_function_field k M) (laurent_const k) y
                        (laurent_qexpand k l (modular_jq k)) IN
             ec_ssjset q k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[x0_function_field]) THEN
  REWRITE_TAC[x0_function_field] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ss_hasse_saved_interface;;
type_invention_error := mg_ss_hasse_saved_tie;;
