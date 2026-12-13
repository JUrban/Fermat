(* ========================================================================= *)
(* THE FUNCTION U j / j(q^q) IN A PROLONGATION TUPLE OF X_0(N q), AND THE    *)
(* ORDERS AT THE PLACES OVER THE CUSPS READ BY THE ATKIN-LEHNER INVOLUTION.  *)
(*                                                                           *)
(* Let q be a prime not dividing N, v a valuation ring over q of an          *)
(* algebraically closed field k0 over the rationals, F the function field    *)
(* of X_0(N q) over k0, and (redbar, iota, (w1,r1), (w2,r2)) a prolongation  *)
(* tuple of v to F. Let U be the modular unit Delta(z) / Delta(q z) and      *)
(* vt = U j / j(q^q), the cube of E_4(z) / E_4(q z). This file proves:       *)
(*  - X0NQ_ATKIN_LEHNER_BAR_J, X0NQ_ATKIN_LEHNER_BAR_EQ_FRICKE: the          *)
(*    Atkin-Lehner involution of level N q exchanges j and j(q^q), and on    *)
(*    the field of level q it is the Fricke involution of level q;           *)
(*  - X0NQ_POLE_PLACE_LEVEL_PRIME: at a place W of F at which j has a pole   *)
(*    the orders of the functions of level q are one positive multiple of    *)
(*    their q-expansion orders, or of the q-expansion orders of their        *)
(*    images under the Atkin-Lehner involution;                              *)
(*  - X0NQ_CUSP_UNIT_ATKIN_LEHNER: the involution maps vt to q^12 / vt;      *)
(*  - X0NQ_TUPLE_FST_RESIDUE_J, X0NQ_TUPLE_FST_UNIT_QUOTIENT: j and j(q^q)   *)
(*    lie in the first ring with residues j and j^q, and u j / j(q^q) lies   *)
(*    in it with residue (the residue of u) / j^(q - 1) when u does with     *)
(*    residue not zero;                                                      *)
(*  - X0NQ_TUPLE_CUSP_UNIT: vt is not zero and lies in the first ring with   *)
(*    residue not zero; q^12 / vt lies in the first ring with residue zero   *)
(*    and in the second ring with second residue the first residue of vt;    *)
(*    that residue is the residue of U divided by j^(q - 1), and read over   *)
(*    k it has the value 1 at every place of X_0(N) where j has a pole; vt   *)
(*    and q^12 / vt have order zero at every place of F where j has a pole   *)
(*    and at every place where j and j(q^q) have order zero.                 *)
(* The theorems on the Atkin-Lehner involution rest on the existence of an   *)
(* Atkin-Lehner automorphism of the function field of X_0(N q) over the      *)
(* rationals for a prime q not dividing N, the theorem                       *)
(* EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of                    *)
(* FLT/modcurve_atkinlehnerexists.ml.                                        *)
(*                                                                           *)
(* How the proofs go. Two homomorphisms of the field of level q that agree   *)
(* on the constants, on j and on j(q^q) are equal. The first residue of a    *)
(* series with coefficients in v is its coefficientwise reduction, and       *)
(* j(q^q) reduces to j^q in characteristic q. The residue of U read over k   *)
(* is the product of the (j - a)^(12 DIV (width of a)) over the              *)
(* supersingular values a (X0NQ_TUPLE_MODULAR_UNIT_RESIDUE_PRODUCT); it has  *)
(* q-expansion order 1 - q, so the exponents sum to q - 1                    *)
(* (X0_SSJ_PRODUCT_EXPONENT_SUM), and where j has a pole each (j - a) / j    *)
(* has the value 1 (CURVE_EVAL_POLE_PRODUCT,                                 *)
(* X0_POLE_PLACE_SSJ_PRODUCT_VALUE).                                         *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*  - FIELD_MUL_INV_QUOTIENT, FIELD_MUL_DIV_MUL_CANCEL, FIELD_SUB_MUL_INV:   *)
(*    three identities in a field;                                           *)
(*  - CURVE_EVAL_POLE_SUB_CONST, CURVE_EVAL_POLE_PRODUCT: values at a place  *)
(*    of degree 1 where x has a pole;                                        *)
(*  - X0_SSJ_PRODUCT_EXPONENT_SUM, X0_POLE_PLACE_SSJ_PRODUCT_VALUE: the      *)
(*    product over the supersingular values where j has a pole.              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 15 theorems of this file are kept.  *)

(* The needs lines. The lines with priorities make the file of the residues  *)
(* of j be read under an order of the numeral priorities under which it has  *)
(* been read before.                                                         *)
let mg_x0model_cuspunit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cusptrace.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_tuple.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_residuejfun.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_frame.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_x0model_cuspunit_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution of level N q on the field of level q.         *)
(* ------------------------------------------------------------------------- *)

(* It exchanges j and j(q^q).                                                *)
let X0NQ_ATKIN_LEHNER_BAR_J = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N)
        ==> atkin_lehner_bar k0 hq N q (modular_jbar k0 hq) =
            modular_jnbar k0 hq q /\
            atkin_lehner_bar k0 hq N q (modular_jnbar k0 hq q) =
            modular_jbar k0 hq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `atkin_lehner_involution_full N q`;
                 `atkin_lehner_bar (k0:B ring) hq N q`; `1`]
    BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP) THEN
  ASM_REWRITE_TAC[DIVIDES_1; ARITH_EQ; MULT_CLAUSES] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ] THEN
  ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
               MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The residue field of a valuation ring over q, and j and j(q^q) in the     *)
(* first ring of a prolongation tuple.                                       *)
(* ------------------------------------------------------------------------- *)

(* In a prolongation tuple over a valuation ring over q the functions j and  *)
(* j(q^q) lie in the first ring, with first residues j and j^q.              *)
(* (The local lemma: a field onto which a valuation ring over a prime q      *)
(* maps with its maximal ideal as kernel has characteristic q; it is the     *)
(* statement of VALUATION_LIES_OVER_RESIDUE_MAP_CHAR of                      *)
(* FLT/mg_x0inst_charts.ml, a file that is not loaded here.)                 *)
let X0NQ_TUPLE_FST_RESIDUE_J =
  let residue_char = prove
   (`!(k0:B ring) v m q (kr:C ring) (res:B->C).
          prime q /\ valuation_lies_over k0 (v,m) q /\ field kr /\
          ring_homomorphism(subring_generated k0 v,kr) res /\
          (!a. a IN v ==> (res a = ring_0 kr <=>
                           a = ring_0 k0 \/ ~(ring_inv k0 a IN v)))
          ==> ring_char kr = q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`kr:C ring`; `q:num`] RING_CHAR_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:num` o MATCH_MP
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `maximal_ideal (subring_generated (k0:B ring) v) m` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM]) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM] THEN STRIP_TAC THEN ASM_SIMP_TAC[]) in
  prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v m (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ valuation_lies_over k0 (v,m) q /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        (!a. a IN v ==> (res a = ring_0 kr <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> modular_jbar k0 hq IN w1 /\
            r1(modular_jbar k0 hq) = modular_jq kr /\
            modular_jnbar k0 hq q IN w1 /\
            r1(modular_jnbar k0 hq q) =
            ring_pow (x0_function_field_full kr N) (modular_jq kr) q /\
            modular_jq kr IN ring_carrier(x0_function_field_full kr N) /\
            ~(modular_jq kr = ring_0(x0_function_field_full kr N)) /\
            field(x0_function_field_full kr N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`; `q:num`;
                 `kr:C ring`; `res:B->C`] residue_char) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `q:num`]
    MODULAR_JBAR_JNBAR_IN_LAURENT_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `kr:C ring`;
                 `res:B->C`; `q:num`]
    MODULAR_JBAR_JNBAR_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_FUNCTION_FIELD_BAR_SUBLEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    X0_PRIME_LEVEL_CUSP_ORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> LABEL_TAC "c7" (el 6 (CONJUNCTS th))) THEN
  USE_THEN "c7" (MP_TAC o SPEC `modular_jbar (k0:B ring) hq`) THEN
  REMOVE_THEN "c7" (MP_TAC o SPEC `modular_jnbar (k0:B ring) hq q`) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[X0_FULL_SUBFIELD; X0_FULL_MODULAR_JQ;
               MODULAR_JQ_QEXPAND_CHAR] THEN
  REWRITE_TAC[x0_function_field_full; RING_POW_SUBFIELD_GENERATED;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[MODULAR_JQ_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* The function U j / j(q^q) and the Atkin-Lehner involution.                *)
(* ------------------------------------------------------------------------- *)

(* Two identities in a field.                                                *)
let FIELD_MUL_INV_QUOTIENT = prove
 (`!f c u x y:A.
        field f /\ c IN ring_carrier f /\ u IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(u = ring_0 f) /\ ~(x = ring_0 f) /\ ~(y = ring_0 f)
        ==> ring_div f (ring_mul f (ring_mul f c (ring_inv f u)) y) x =
            ring_mul f c (ring_inv f (ring_div f (ring_mul f u x) y))`,
  FIELD_TAC);;

let FIELD_MUL_DIV_MUL_CANCEL = prove
 (`!f a x p:A.
        field f /\ a IN ring_carrier f /\ x IN ring_carrier f /\
        p IN ring_carrier f /\ ~(x = ring_0 f) /\ ~(p = ring_0 f)
        ==> ring_div f (ring_mul f a x) (ring_mul f x p) = ring_div f a p`,
  FIELD_TAC);;

(* The involution maps the function to the constant q^12 divided by it       *)
(* (it exchanges j and j(q^q), and maps the unit to q^12 divided by the      *)
(* unit).                                                                    *)
let X0NQ_CUSP_UNIT_ATKIN_LEHNER = prove
 (`!(k0:B ring) (hq:real->B) N q u vt.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N) /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        vt = ring_div (modular_function_field_bar k0 hq (N * q))
               (ring_mul (modular_function_field_bar k0 hq (N * q)) u
                  (modular_jbar k0 hq))
               (modular_jnbar k0 hq q)
        ==> atkin_lehner_bar k0 hq N q vt IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q vt =
            ring_div (modular_function_field_bar k0 hq (N * q))
              (ring_mul (modular_function_field_bar k0 hq (N * q))
                 (atkin_lehner_bar k0 hq N q u) (modular_jnbar k0 hq q))
              (modular_jbar k0 hq) /\
            atkin_lehner_bar k0 hq N q vt =
            ring_mul (modular_function_field_bar k0 hq (N * q))
              (laurent_const k0 (hq(&q pow 12)))
              (ring_inv (modular_function_field_bar k0 hq (N * q)) vt) /\
            atkin_lehner_bar k0 hq N q (atkin_lehner_bar k0 hq N q vt) = vt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l; el 4 l] THEN
    LABEL_TAC "ud" (SYM(el 5 l)) THEN LABEL_TAC "vd" (SYM(el 6 l))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `u:((1->num)->B)#((1->num)->B)->bool`;
                 `vt:((1->num)->B)#((1->num)->B)->bool`] X0NQ_CUSP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
             CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_J) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ATKIN_LEHNER_BAR_IN_CARRIER; ATKIN_LEHNER_BAR_INVOLUTION] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `atkin_lehner_bar (k0:B ring) hq N q`] FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_mul (modular_function_field_bar k0 hq (N * q))
         (u:((1->num)->B)#((1->num)->B)->bool) (modular_jbar k0 hq)`;
      `modular_jnbar (k0:B ring) hq q`]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `atkin_lehner_bar (k0:B ring) hq N q`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`u:((1->num)->B)#((1->num)->B)->bool`;
      `modular_jbar (k0:B ring) hq`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_ATKIN_LEHNER_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `laurent_const k0 ((hq:real->B)(&q pow 12)) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k0:B ring` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rational_field` THEN
      ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_CLOSED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const k0 ((hq:real->B)(&q pow 12))`;
    `u:((1->num)->B)#((1->num)->B)->bool`;
    `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`]
    FIELD_MUL_INV_QUOTIENT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The first ring of a prolongation tuple: the quotients u j / j(q^q) and    *)
(* a j(q^q) / j for u in the ring with residue not zero and a in the ring    *)
(* with residue zero.                                                        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_FST_UNIT_QUOTIENT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v m (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 u au.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ valuation_lies_over k0 (v,m) q /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        (!a. a IN v ==> (res a = ring_0 kr <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        u IN w1 /\ ~(r1 u = ring_0(x0_function_field_full kr N)) /\
        au IN w1 /\ r1 au = ring_0(x0_function_field_full kr N)
        ==> ring_div (modular_function_field_bar k0 hq (N * q))
              (ring_mul (modular_function_field_bar k0 hq (N * q)) u
                 (modular_jbar k0 hq))
              (modular_jnbar k0 hq q) IN w1 /\
            r1(ring_div (modular_function_field_bar k0 hq (N * q))
                 (ring_mul (modular_function_field_bar k0 hq (N * q)) u
                    (modular_jbar k0 hq))
                 (modular_jnbar k0 hq q)) =
            ring_div (x0_function_field_full kr N) (r1 u)
              (ring_pow (x0_function_field_full kr N) (modular_jq kr)
                 (q - 1)) /\
            ~(ring_div (x0_function_field_full kr N) (r1 u)
                (ring_pow (x0_function_field_full kr N) (modular_jq kr)
                   (q - 1)) =
              ring_0(x0_function_field_full kr N)) /\
            ring_div (modular_function_field_bar k0 hq (N * q))
              (ring_mul (modular_function_field_bar k0 hq (N * q)) au
                 (modular_jnbar k0 hq q))
              (modular_jbar k0 hq) IN w1 /\
            r1(ring_div (modular_function_field_bar k0 hq (N * q))
                 (ring_mul (modular_function_field_bar k0 hq (N * q)) au
                    (modular_jnbar k0 hq q))
                 (modular_jbar k0 hq)) =
            ring_0(x0_function_field_full kr N)`,
  let unit_th = REWRITE_RULE[IMP_CONJ] CHART_FIBRE_REGPRO_UNIT in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
    `iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`]
    X0NQ_TUPLE_FST_RESIDUE_J) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> ASSUME_TAC (el 4 (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  SUBGOAL_THEN
   `~(ring_pow (x0_function_field_full kr N) (modular_jq (kr:C ring)) q =
      ring_0(x0_function_field_full kr N)) /\
    ~(ring_pow (x0_function_field_full kr N) (modular_jq (kr:C ring))
        (q - 1) = ring_0(x0_function_field_full kr N)) /\
    ring_pow (x0_function_field_full kr N) (modular_jq (kr:C ring))
      (q - 1) IN ring_carrier(x0_function_field_full kr N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_POW]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `modular_jnbar (k0:B ring) hq q` o
    MATCH_MP unit_th) THEN
  FIRST_ASSUM(MP_TAC o SPEC `modular_jbar (k0:B ring) hq` o
    MATCH_MP unit_th) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  SUBGOAL_THEN
   `ring_pow (x0_function_field_full kr N) (modular_jq (kr:C ring))
      (SUC(q - 1)) =
    ring_mul (x0_function_field_full kr N) (modular_jq kr)
      (ring_pow (x0_function_field_full kr N) (modular_jq kr) (q - 1))`
  MP_TAC THENL [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(q = 0) ==> SUC(q - 1) = q`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM ring_div] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_DIV_MUL_CANCEL THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[FIELD_DIV_EQ_0];
    ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_MUL; RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Values at a place of degree 1 where x has a pole.                         *)
(* ------------------------------------------------------------------------- *)

let FIELD_SUB_MUL_INV = prove
 (`!f x c:A.
        field f /\ x IN ring_carrier f /\ c IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> ring_mul f (ring_sub f x c) (ring_inv f x) =
            ring_add f (ring_1 f) (ring_mul f (ring_neg f c) (ring_inv f x))`,
  FIELD_TAC);;

(* There 1 / x has the value 0, and (x - a) / x has the value 1 for every    *)
(* constant a.                                                               *)
let CURVE_EVAL_POLE_SUB_CONST = prove
 (`!k l (h:A->B) y x a.
        field_extension (k,l) h /\ curve_place (k,l) h y /\
        curve_place_degree (k,l) h y = 1 /\
        x IN ring_carrier l /\ curve_ord l y x < &0 /\ a IN ring_carrier k
        ==> ~(x = ring_0 l) /\ ring_inv l x IN ring_carrier l /\
            ring_inv l x IN y /\
            curve_eval (k,l) h y (ring_inv l x) = ring_0 k /\
            ring_mul l (ring_sub l x (h a)) (ring_inv l x) IN y /\
            curve_eval (k,l) h y
              (ring_mul l (ring_sub l x (h a)) (ring_inv l x)) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [ring_monomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_NONZERO THEN EXISTS_TAC `y:B->bool` THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h a IN y /\ h(ring_neg k a) IN y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_NEG]; ALL_TAC] THEN
  ABBREV_TAC `t = ring_inv l (x:B)` THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l /\ ~(t = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < curve_ord l y (t:B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`; `t:B`]
      CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) y t = ring_0 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`; `t:B`]
      CURVE_EVAL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_sub l x ((h:A->B) a)) t =
    ring_add l (ring_1 l) (ring_mul l (h(ring_neg k a)) t)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    EXPAND_TAC "t" THEN MATCH_MP_TAC FIELD_SUB_MUL_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B)(ring_neg k a)) t IN y` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; CURVE_EVAL_CONST;
               CURVE_EVAL_1; RING_NEG; RING_MUL_RZERO; RING_ADD_RZERO;
               RING_1]);;

(* There the product over a finite set s of constants of the powers          *)
(* (x - a)^(n a), divided by x^(nsum s n), has the value 1.                  *)
let CURVE_EVAL_POLE_PRODUCT = prove
 (`!k l (h:A->B) y x (n:A->num) s.
        field_extension (k,l) h /\ curve_place (k,l) h y /\
        curve_place_degree (k,l) h y = 1 /\
        x IN ring_carrier l /\ curve_ord l y x < &0 /\
        FINITE s /\ s SUBSET ring_carrier k
        ==> ring_product l s (\a. ring_pow l (ring_sub l x (h a)) (n a)) IN
            ring_carrier l /\
            ring_mul l
              (ring_product l s (\a. ring_pow l (ring_sub l x (h a)) (n a)))
              (ring_pow l (ring_inv l x) (nsum s n)) IN y /\
            curve_eval (k,l) h y
              (ring_mul l
                 (ring_product l s
                    (\a. ring_pow l (ring_sub l x (h a)) (n a)))
                 (ring_pow l (ring_inv l x) (nsum s n))) = ring_1 k`,
  let swap = prove
   (`!f a b c d:A.
          field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
          c IN ring_carrier f /\ d IN ring_carrier f
          ==> ring_mul f (ring_mul f a d) (ring_mul f b c) =
              ring_mul f (ring_mul f a b) (ring_mul f d c)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT
   `a /\ b /\ c /\ d /\ e /\ f /\ g ==> p <=>
    a /\ b /\ c /\ d /\ e ==> f ==> g ==> p`] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [ring_monomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_inv l (x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> (h:A->B) a IN ring_carrier l /\
            ring_mul l (ring_sub l x (h a)) (ring_inv l x) IN y /\
            curve_eval (k,l) h y
              (ring_mul l (ring_sub l x (h a)) (ring_inv l x)) = ring_1 k`
  (LABEL_TAC "fa") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`; `x:B`;
                   `a:A`] CURVE_EVAL_POLE_SUB_CONST) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; ring_pow] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; CURVE_EVAL_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "fa" (MP_TAC o SPEC `a:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow l (ring_sub l x ((h:A->B) a)) (n a) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUB]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; RING_POW_ADD;
               RING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul l
     (ring_mul l (ring_pow l (ring_sub l x ((h:A->B) a)) (n a))
        (ring_product l s (\a. ring_pow l (ring_sub l x (h a)) (n a))))
     (ring_mul l (ring_pow l (ring_inv l x) (n a))
        (ring_pow l (ring_inv l x) (nsum s n))) =
    ring_mul l
     (ring_pow l (ring_mul l (ring_sub l x (h a)) (ring_inv l x)) (n a))
     (ring_mul l
        (ring_product l s (\a. ring_pow l (ring_sub l x (h a)) (n a)))
        (ring_pow l (ring_inv l x) (nsum s n)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_SUB] THEN
    MATCH_MP_TAC swap THEN ASM_SIMP_TAC[RING_POW; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (ring_mul l (ring_sub l x ((h:A->B) a)) (ring_inv l x))
      (n a) IN y`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_POW; RING_POW_ONE; RING_MUL_LID;
               RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The product of the (j - a)^(12 DIV (width of a)) over the supersingular   *)
(* values a, in the function field of X_0(N) over an algebraically closed    *)
(* field k of characteristic q, at the places where j has a pole.            *)
(* ------------------------------------------------------------------------- *)

(* If the product has q-expansion order 1 - q, the exponents sum to q - 1    *)
(* (the product times (1 / j)^(the sum) has the value 1 at the place of the  *)
(* q-expansion, where 1 / j has order 1).                                    *)
let X0_SSJ_PRODUCT_EXPONENT_SUM = prove
 (`!(k:A ring) q N p.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ ~(p = ring_0(x0_function_field k N)) /\
        ring_product (x0_function_field k N) (ec_ssjset q k)
          (\a. ring_pow (x0_function_field k N)
                 (ring_sub (x0_function_field k N) (modular_jq k)
                    (laurent_const k a))
                 (12 DIV ec_jwidth_char k q a)) = p /\
        laurent_ord k p = &1 - &q
        ==> nsum (ec_ssjset q k) (\a. 12 DIV ec_jwidth_char k q a) = q - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ec_ssjset q (k:A ring)) /\ ec_ssjset q k SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_ssjset; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = ring_0(x0_function_field (k:A ring) N))` THEN
    REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`;
    `modular_jq (k:A ring)`] LAURENT_QADIC_PLACE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LAURENT_ORD_MODULAR_JQ; SUBSET_UNION] THEN
    REWRITE_TAC[x0_function_field] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; FORALL_IN_INSERT;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND];
    ALL_TAC] THEN
  ABBREV_TAC
   `y0 = {x | x IN ring_carrier(x0_function_field (k:A ring) N) /\
              (x = ring_0(laurent_field k) \/ &0 <= laurent_ord k x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord0")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`;
    `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field k N) y0 (modular_jq (k:A ring)) = -- &1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_ORD_MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq (k:A ring) = ring_0(x0_function_field k N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_NONZERO THEN
    EXISTS_TAC `y0:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`;
    `\a:A. 12 DIV ec_jwidth_char (k:A ring) q a`; `ec_ssjset q (k:A ring)`]
    CURVE_EVAL_POLE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  ABBREV_TAC
   `n = nsum (ec_ssjset q (k:A ring)) (\a. 12 DIV ec_jwidth_char k q a)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field k N) y0
      (p:((1->num)->A)#((1->num)->A)->bool) = &1 - &q`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (x0_function_field k N) (modular_jq (k:A ring)) IN
    ring_carrier(x0_function_field k N) /\
    ~(ring_inv (x0_function_field k N) (modular_jq (k:A ring)) =
      ring_0(x0_function_field k N))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_mul (x0_function_field k N) p
          (ring_pow (x0_function_field k N)
             (ring_inv (x0_function_field k N) (modular_jq (k:A ring)))
             n)` THEN
  SUBGOAL_THEN
   `z IN ring_carrier(x0_function_field (k:A ring) N) /\
    ~(z = ring_0(x0_function_field k N))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field k N) y0
      (z:((1->num)->A)#((1->num)->A)->bool) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `z:((1->num)->A)#((1->num)->A)->bool`] CURVE_EVAL_EQ_0) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `z:((1->num)->A)#((1->num)->A)->bool`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field k N) y0
      (ring_inv (x0_function_field k N) (modular_jq (k:A ring))) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `modular_jq (k:A ring)`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field k N) y0
      (ring_pow (x0_function_field k N)
         (ring_inv (x0_function_field k N) (modular_jq (k:A ring))) n) = &n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `ring_inv (x0_function_field k N) (modular_jq (k:A ring))`; `n:num`]
      CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `p:((1->num)->A)#((1->num)->A)->bool`;
    `ring_pow (x0_function_field k N)
       (ring_inv (x0_function_field k N) (modular_jq (k:A ring))) n`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
  REWRITE_TAC[INT_ARITH `&0:int = (&1 - q) + n <=> n + &1 = q`;
              INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  ARITH_TAC);;

(* Then the product divided by j^(q - 1) has the value 1 at every place of   *)
(* X_0(N) over k where j has a pole.                                         *)
let X0_POLE_PLACE_SSJ_PRODUCT_VALUE = prove
 (`!(k:A ring) q N p y.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ ~(p = ring_0(x0_function_field k N)) /\
        ring_product (x0_function_field k N) (ec_ssjset q k)
          (\a. ring_pow (x0_function_field k N)
                 (ring_sub (x0_function_field k N) (modular_jq k)
                    (laurent_const k a))
                 (12 DIV ec_jwidth_char k q a)) = p /\
        laurent_ord k p = &1 - &q /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        curve_ord (x0_function_field k N) y (modular_jq k) < &0
        ==> ring_div (x0_function_field k N) p
              (ring_pow (x0_function_field k N) (modular_jq k) (q - 1)) IN y /\
            (ring_div (x0_function_field k N) p
               (ring_pow (x0_function_field k N) (modular_jq k) (q - 1)) =
             laurent_const k (ring_1 k) \/
             &0 < curve_ord (x0_function_field k N) y
                    (ring_sub (x0_function_field k N)
                       (ring_div (x0_function_field k N) p
                          (ring_pow (x0_function_field k N) (modular_jq k)
                             (q - 1)))
                       (laurent_const k (ring_1 k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `p:((1->num)->A)#((1->num)->A)->bool`]
    X0_SSJ_PRODUCT_EXPONENT_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ec_ssjset q (k:A ring)) /\ ec_ssjset q k SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_ssjset; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`;
    `\a:A. 12 DIV ec_jwidth_char (k:A ring) q a`; `ec_ssjset q (k:A ring)`]
    CURVE_EVAL_POLE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (x0_function_field k N) p
      (ring_pow (x0_function_field k N) (modular_jq (k:A ring)) (q - 1)) =
    ring_mul (x0_function_field k N) p
      (ring_pow (x0_function_field k N)
         (ring_inv (x0_function_field k N) (modular_jq k)) (q - 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_INV_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_mul (x0_function_field k N) p
          (ring_pow (x0_function_field k N)
             (ring_inv (x0_function_field k N) (modular_jq (k:A ring)))
             (q - 1))` THEN
  SUBGOAL_THEN `z IN ring_carrier(x0_function_field (k:A ring) N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z = laurent_const (k:A ring) (ring_1 k)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `z:((1->num)->A)#((1->num)->A)->bool`; `ring_1 (k:A ring)`]
    CURVE_EVAL_EQ_CONST) THEN
  ASM_SIMP_TAC[RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The map iota of a prolongation tuple on a quotient a / j^(q - 1), and the *)
(* q-expansion order of its values.                                          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_IOTA_QUOTIENT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 a.
        field kr /\ field k /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        a IN ring_carrier(x0_function_field_full kr N) /\
        ~(a = ring_0(x0_function_field_full kr N))
        ==> iota(ring_div (x0_function_field_full kr N) a
                   (ring_pow (x0_function_field_full kr N) (modular_jq kr)
                      (q - 1))) =
            ring_div (x0_function_field k N) (iota a)
              (ring_pow (x0_function_field k N) (modular_jq k) (q - 1)) /\
            laurent_ord k (iota a) = laurent_ord kr a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 2 l) THEN
    LABEL_TAC "ic" (el 3 l)) THEN
  MP_TAC(ISPECL [`kr:C ring`; `N:num`] X0_FULL_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`kr:C ring`; `N:num`] X0_FULL_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier(laurent_field (kr:C ring)) /\
    ~(a = ring_0(laurent_field kr))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(a = ring_0(x0_function_field_full (kr:C ring) N))` THEN
    UNDISCH_TAC `a IN ring_carrier(x0_function_field_full (kr:C ring) N)` THEN
    REWRITE_TAC[x0_function_field_full; CONJUNCT2 SUBFIELD_GENERATED] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "ic" (MP_TAC o SPEC `modular_jq (kr:C ring)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`x0_function_field_full (kr:C ring) N`;
      `x0_function_field (k:A ring) N`;
      `iota:(((1->num)->C)#((1->num)->C)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`a:((1->num)->C)#((1->num)->C)->bool`;
      `ring_pow (x0_function_field_full kr N) (modular_jq (kr:C ring))
         (q - 1)`]) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`x0_function_field_full (kr:C ring) N`;
      `x0_function_field (k:A ring) N`;
      `iota:(((1->num)->C)#((1->num)->C)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`modular_jq (kr:C ring)`; `q - 1`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP];
    REMOVE_THEN "ic" (MP_TAC o SPEC `a:((1->num)->C)#((1->num)->C)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC LAURENT_ORD_COEFFMAP THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The function U j / j(q^q) in a prolongation tuple.                        *)
(* ------------------------------------------------------------------------- *)

(* It is not zero and lies in the first ring with residue not zero; its      *)
(* image under the Atkin-Lehner involution is q^12 divided by it, lies in    *)
(* the first ring with residue zero and in the second ring with second       *)
(* residue the first residue of the function; that residue is the residue    *)
(* of U divided by j^(q - 1), and read over k it has the value 1 wherever j  *)
(* has a pole; the function and its image have order zero at every place of  *)
(* level N q where j has a pole or where j and j(q^q) have order zero.       *)
let X0NQ_TUPLE_CUSP_UNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 u vt.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N) /\
   u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
   vt = ring_div (modular_function_field_bar k0 hq (N * q))
          (ring_mul (modular_function_field_bar k0 hq (N * q)) u
             (modular_jbar k0 hq))
          (modular_jnbar k0 hq q)
   ==> vt IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
       ~(vt = ring_0(modular_function_field_bar k0 hq (N * q))) /\
       atkin_lehner_bar k0 hq N q vt IN
           ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
       vt IN w1 /\ ~(r1 vt = ring_0(x0_function_field_full kr N)) /\
       atkin_lehner_bar k0 hq N q vt IN w1 /\
       r1(atkin_lehner_bar k0 hq N q vt) =
           ring_0(x0_function_field_full kr N) /\
       atkin_lehner_bar k0 hq N q vt IN w2 /\
       r2(atkin_lehner_bar k0 hq N q vt) = r1 vt /\
       atkin_lehner_bar k0 hq N q vt =
       ring_mul (modular_function_field_bar k0 hq (N * q))
          (laurent_const k0 (hq(&q pow 12)))
          (ring_inv (modular_function_field_bar k0 hq (N * q)) vt) /\
       r1 vt =
       ring_div (x0_function_field_full kr N) (r1 u)
          (ring_pow (x0_function_field_full kr N) (modular_jq kr) (q - 1)) /\
       (!y. curve_place (k,x0_function_field k N) (laurent_const k) y /\
            curve_ord (x0_function_field k N) y (modular_jq k) < &0
            ==> iota(r1 vt) IN y /\
                (iota(r1 vt) = laurent_const k (ring_1 k) \/
                 &0 < curve_ord (x0_function_field k N) y
                        (ring_sub (x0_function_field k N) (iota(r1 vt))
                           (laurent_const k (ring_1 k))))) /\
       (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0) W /\
            (curve_ord (modular_function_field_bar k0 hq (N * q)) W
                (modular_jbar k0 hq) < &0 \/
             curve_ord (modular_function_field_bar k0 hq (N * q)) W
                (modular_jbar k0 hq) = &0 /\
             curve_ord (modular_function_field_bar k0 hq (N * q)) W
                (modular_jnbar k0 hq q) = &0)
            ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W vt =
                &0 /\
                curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (atkin_lehner_bar k0 hq N q vt) = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast l)) THEN
    LABEL_TAC "ud" (SYM(last(butlast l))) THEN
    LABEL_TAC "vd" (SYM(last l))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_PLACE_SPECIALIZATION_FRAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `u:((1->num)->B)#((1->num)->B)->bool`;
                 `vt:((1->num)->B)#((1->num)->B)->bool`] X0NQ_CUSP_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `u:((1->num)->B)#((1->num)->B)->bool`;
                 `vt:((1->num)->B)#((1->num)->B)->bool`]
    X0NQ_CUSP_UNIT_ATKIN_LEHNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 0 l) THEN LABEL_TAC "alq" (SYM(el 1 l)) THEN
    LABEL_TAC "alc" (SYM(el 2 l)) THEN LABEL_TAC "alal" (el 3 l)) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 3 l; el 4 l; el 5 l; el 6 l]) THEN
  MP_TAC(INST
   [`atkin_lehner_bar (k0:B ring) hq N q u`,
    `au:((1->num)->B)#((1->num)->B)->bool`]
   (SPEC_ALL X0NQ_TUPLE_FST_UNIT_QUOTIENT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "vd" (fun vd -> USE_THEN "alq" (fun alq ->
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[vd; alq]))) THEN
  MP_TAC(INST
   [`atkin_lehner_bar (k0:B ring) hq N q vt`,
    `x:((1->num)->B)#((1->num)->B)->bool`]
   (SPEC_ALL X0NQ_TUPLE_ATKIN_LEHNER_SND)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) u IN
      ring_carrier(x0_function_field_full kr N)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
      DISCH_THEN(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING o el 4 o
                 CONJUNCTS) THEN
      DISCH_THEN(MATCH_MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(INST
     [`(r1:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool)) u`,
      `a:((1->num)->C)#((1->num)->C)->bool`]
     (SPEC_ALL X0NQ_TUPLE_IOTA_QUOTIENT)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    MP_TAC(SPEC `u:((1->num)->B)#((1->num)->B)->bool`
     (GEN `f:((1->num)->B)#((1->num)->B)->bool`
       (SPEC_ALL X0F_MODULAR_UNIT_FST_INTEGER))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_RESIDUE_PRODUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      ASSUME_TAC(el 1 l) THEN ASSUME_TAC(SYM(el 3 l))) THEN
    MP_TAC(INST
     [`(iota:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->C)#((1->num)->C)->bool)) u)`,
      `p:((1->num)->A)#((1->num)->A)->bool`]
     (SPEC_ALL X0_POLE_PLACE_SSJ_PRODUCT_VALUE)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `u:((1->num)->B)#((1->num)->B)->bool`;
                   `vt:((1->num)->B)#((1->num)->B)->bool`;
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      X0NQ_CUSP_UNIT_ORD) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_x0model_cuspunit_saved_interface;;
type_invention_error := mg_x0model_cuspunit_saved_tie;;
