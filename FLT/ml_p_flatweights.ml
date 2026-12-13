(* ========================================================================= *)
(* Tame inertia weights of flat representations (Raynaud's exponents at e =  *)
(* 1), for modularity lifting: the statements C3, C4, W2, W1 below.          *)
(*                                                                           *)
(* Throughout k is an algebraically closed field of characteristic 0 that is *)
(* Galois over its prime field (the algebraic numbers), (v,m) a place of k   *)
(* over the prime p (valuation_lies_over), Iv its inertia group, RK = v/m    *)
(* the residue field, and for z^(p^f - 1) = p the tame character of level f  *)
(* is th(t) = residue of t(z)/z (tame_character (k,v,m) z).                  *)
(*                                                                           *)
(* C3  TAME_CHARACTER_POW_CYCLOTOMIC: th^((p^f - 1)/(p - 1)) is the          *)
(*     cyclotomic character mod p on Iv (p = unit * (zeta - 1)^(p - 1), by   *)
(*     the product of 1 - zeta^j over the j prime to p).                     *)
(* C4  Raynaud's exponents. The general relation is                          *)
(*     FVECT_HOPF_ORDER_EIGEN_POWER: for a line M over a field Fq of q = p^f *)
(*     elements with a Hopf order over a DVR in which p is irreducible, the  *)
(*     eigenfunction Y1 of weight 1 has Y1(e0)^(q - 1) = unit * p^j with j = *)
(*     sum a_i p^i, a_i <= 1 (from the power relations of fvectschemes.ml).  *)
(*     With the Teichmueller datum of a GIVEN io: Fq -> RK                   *)
(*     (QBAR_TEICHMULLER_DATUM_RESIDUE) this gives the line form             *)
(*     FVECT_HOPF_ORDER_TAME_CHARACTER: Iv acts on M by scalars c with       *)
(*     io(c) = th^j, for EVERY io. A simple module is a line                 *)
(*     (GROUP_ACTION_SIMPLE_FIELD_LINE: wild inertia acts trivially, the     *)
(*     action is commutative), which gives the form for simple modules       *)
(*     FLAT_GALOIS_MODULE_SIMPLE_TAME_CHARACTER. The form for a character    *)
(*     with values in a finite field is                                      *)
(*     FVECT_HOPF_ORDER_TAME_CHARACTER_FIELD.                                *)
(* W2  GALOIS_REP_FLAT_INERTIA_TAME_WEIGHTS (every level f): the character   *)
(*     of a common eigenvector of Iv over RK for a residual representation   *)
(*     flat at p is th^j with digits <= 1. The F_(p^f)-line of the           *)
(*     eigenvector is flat: it lies in F1^N for a finite layer F1 of RK,     *)
(*     which is flat by pushforward of the level {0} of galois_rep_flat_at   *)
(*     (MLFW_FLAT_VECTORS, MLFW_FLAT_EIGENLINE). No composition series and   *)
(*     no change of level is used.                                           *)
(* W1  GALOIS_REP_FLAT_INERTIA_IRREDUCIBLE_TAME: if Iv has no stable line in *)
(*     F_p^2, it has eigenvectors over RK with the characters th and th^p    *)
(*     of level 2 (the matrices commute by C4 for the simple module F_p^2,   *)
(*     a common eigenvector exists, W2 at f = 2, and the digits (0,0),       *)
(*     (1,1) would give a stable line).                                      *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   VALUATION_SUBRING_POW_UNIT,                                             *)
(*   RING_PRODUCT_ONE_SUB_PRIMITIVE_ROOTS_PRIME,                             *)
(*   FVECT_HOPF_ORDER_EIGEN_POWER,                                           *)
(*   QBAR_TEICHMULLER_DATUM_RESIDUE, GROUP_ACTION_SIMPLE_FIELD_LINE,         *)
(*   FVECT_HOPF_ORDER_TAME_CHARACTER, _FIELD,                                *)
(*   FLAT_GALOIS_MODULE_SIMPLE_TAME_CHARACTER,                               *)
(*   RING_MATRIX_VECTOR_MUL_SUBFIELD_GENERATED, RING_VECTOR_GROUP_POW,       *)
(*   RING_MATRIX_2_COMMON_EIGENVECTOR.                                       *)
(*   Lemmas named MLFW_ are local.                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 50 theorems of this file are kept.  *)

let ml_p_flatweights_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/fvectschemes.ml";;
type_invention_error := false;;
needs "FLT/raynaud.ml";;
type_invention_error := false;;
needs "FLT/tamecharacter.ml";;
type_invention_error := false;;
needs "FLT/valuationtr18.ml";;
type_invention_error := false;;
needs "Library/dickson.ml";;
type_invention_error := true;;

let ml_p_flatweights_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ------------------------------------------------------------------------- *)
(* ASM_REWRITE_TAC and ASM_SIMP_TAC without the assumption labelled lab, for *)
(* use after an instance of that assumption has been put on the goal (the    *)
(* assumption itself would rewrite its own instance to T).                   *)
(* ------------------------------------------------------------------------- *)

let MLFW_ASM_REWRITE_TAC lab ths :tactic =
  fun (asl,w) ->
    let a0 = concl(assoc lab asl) in
    let asl' = filter (fun (_,a) -> not(aconv (concl a) a0)) asl in
    REWRITE_TAC (map snd asl' @ ths) (asl,w);;

let MLFW_ASM_SIMP_TAC lab ths :tactic =
  fun (asl,w) ->
    let a0 = concl(assoc lab asl) in
    let asl' = filter (fun (_,a) -> not(aconv (concl a) a0)) asl in
    SIMP_TAC (map snd asl' @ ths) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Powers in a valuation subring, a divisibility of exponents, and the       *)
(* value p of the p-th cyclotomic polynomial at 1 as a product over the      *)
(* primitive p-th roots of unity.                                            *)
(* ------------------------------------------------------------------------- *)

(* VALUATION_SUBRING_POW_IN (x^n in v and n > 0 give x in v) is a theorem of *)
(* the tree (ANT/valuation_absolute.ml).                                     *)

let VALUATION_SUBRING_POW_UNIT = prove
 (`!(k:A ring) v x n.
        valuation_subring k v /\ x IN ring_carrier k /\ ~(n = 0) /\
        ring_unit (subring_generated k v) (ring_pow k x n)
        ==> ring_unit (subring_generated k v) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  UNDISCH_TAC `ring_unit (subring_generated k v) (ring_pow k (x:A) n)` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_pow k (ring_0 k:A) n = ring_0 k)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v /\ ring_inv k x IN v` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_POW_IN THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `n:num`] THEN
    ASM_SIMP_TAC[RING_INV; GSYM RING_INV_POW];
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT]]);;


let MLFW_EXP_SUB_1 = prove
 (`!p f. (p EXP f - 1) DIV (p - 1) * (p - 1) = p EXP f - 1`,
  REWRITE_TAC[GSYM DIVIDES_DIV_MULT; DIVIDES_EXP_MINUS1]);;

(* The product of the 1 - z^j over the j < p prime to p is p, for z of       *)
(* order p: the value at 1 of the p-th cyclotomic polynomial.                *)

let RING_PRODUCT_ONE_SUB_PRIMITIVE_ROOTS_PRIME = prove
 (`!(k:A ring) z p.
        integral_domain k /\ prime p /\
        z IN ring_carrier k /\ ring_order k z = p
        ==> ring_product k {j | j < p /\ coprime(j,p)}
              (\j. ring_sub k (ring_1 k) (ring_pow k z j)) =
            ring_of_num k p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `1`]
    CYCLOTOMIC_POLY_EVAL_1_PRIME_POWER) THEN
  ASM_REWRITE_TAC[EXP_1; ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] CYCLOTOMIC_POLY_SPLITS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
    rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < p}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC POLY_X_MINUS_A_IN_CARRIER THEN ASM_SIMP_TAC[RING_POW]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
               POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POW; RING_1]);;

(* Three identities in fields and integral domains used below.               *)

let MLFW_DOMAIN_MUTUAL_INVERSE = prove
 (`!(w:A ring) a b c l.
        integral_domain w /\ a IN ring_carrier w /\ b IN ring_carrier w /\
        c IN ring_carrier w /\ l IN ring_carrier w /\ ~(a = ring_0 w) /\
        ring_mul w a b = l /\ ring_mul w l c = a
        ==> ring_mul w b c = ring_1 w`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`w:A ring`; `a:A`] INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; RING_MUL_RID] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC]);;

let MLFW_FIELD_MUL_INV_CANCEL = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f)
        ==> ring_mul f (ring_mul f a b) (ring_inv f a) = b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_mul f a b) (ring_inv f a) =
    ring_mul f (ring_mul f a (ring_inv f a)) (b:A)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `ring_inv f a:A`]
     (RING_RULE
       `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r
                    ==> ring_mul r (ring_mul r a b) c =
                        ring_mul r (ring_mul r a c) b`)) THEN
    ASM_SIMP_TAC[RING_INV];
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_LID]]);;

let MLFW_FIELD_INV_DIV = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f)
        ==> ring_inv f (ring_div f a b) = ring_div f b a`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic character on tame inertia (C3). For z^(p^f - 1) = p the    *)
(* element y = z^((p^f - 1)/(p - 1)) has y^(p - 1) = p, and for a p-th       *)
(* root of unity ze <> 1 also (ze - 1)^(p - 1) = p * (a unit of v): so the   *)
(* tame characters of y and of ze - 1 agree, and the latter is the           *)
(* cyclotomic exponent (TAME_CHARACTER_SUB_ONE_EQ_OF_NUM).                   *)
(* ------------------------------------------------------------------------- *)

(* For j prime to p: 1 - ze^j = (ze - 1) * u with u a unit of v, by two      *)
(* geometric sums (ze = (ze^j)^x for j x = p y + 1).                         *)

let MLFW_RING_NEG_UNIT = prove
 (`!(r:A ring) la u u' zj.
        la IN ring_carrier r /\ u IN ring_carrier r /\
        u' IN ring_carrier r /\ zj IN ring_carrier r /\
        ring_mul r u u' = ring_1 r /\
        ring_mul r la u = ring_sub r zj (ring_1 r)
        ==> ring_mul r (ring_neg r u) (ring_neg r u') = ring_1 r /\
            ring_sub r (ring_1 r) zj = ring_mul r la (ring_neg r u)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let MLFW_CYCLOTOMIC_UNIT = prove
 (`!(k:A ring) v ze p j.
        field k /\ v subring_of k /\ ze IN v /\ ze IN ring_carrier k /\
        ring_pow k ze p = ring_1 k /\ ~(ze = ring_1 k) /\
        2 <= p /\ j < p /\ coprime(j,p)
        ==> ?u u'. u IN v /\ u' IN v /\ ring_mul k u u' = ring_1 k /\
                   ring_sub k (ring_1 k) (ring_pow k ze j) =
                   ring_mul k (ring_sub k ze (ring_1 k)) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `coprime(0,p)` THEN
    REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`j:num`; `p:num`] BEZOUT_ADD_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `xb:num`
    (X_CHOOSE_THEN `yb:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `coprime(j:num,p)` THEN REWRITE_TAC[coprime] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ze (ring_1 k:A) IN ring_carrier k /\
    ring_sub k (ring_pow k ze j) (ring_1 k:A) IN ring_carrier k /\
    ~(ring_sub k ze (ring_1 k:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1; RING_SUB_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `la = ring_sub k ze (ring_1 k:A)` THEN
  ABBREV_TAC `lj = ring_sub k (ring_pow k ze j) (ring_1 k:A)` THEN
  ABBREV_TAC `u = ring_sum k {e | e < j} (\e. ring_pow k (ze:A) e)` THEN
  ABBREV_TAC
   `u' = ring_sum k {e | e < xb}
           (\e. ring_pow k (ring_pow k (ze:A) j) e)` THEN
  SUBGOAL_THEN `(u:A) IN v /\ (u':A) IN v` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "u'"] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (u':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k la u = (lj:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["la"; "lj"; "u"] THEN
    MATCH_MP_TAC RING_GEOMETRIC_SUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_pow k ze j) xb = (ze:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_POW_1;
                 RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k lj u' = (la:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_pow k (ze:A) j`; `xb:num`]
      RING_GEOMETRIC_SUM) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k u u' = ring_1 k:A` ASSUME_TAC THENL
   [MATCH_MP_TAC MLFW_DOMAIN_MUTUAL_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`la:A`; `lj:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_neg k u:A`; `ring_neg k u':A`] THEN
  ASM_SIMP_TAC[IN_SUBRING_NEG] THEN
  MATCH_MP_TAC MLFW_RING_NEG_UNIT THEN ASM_SIMP_TAC[RING_POW]);;

let MLFW_RING_PROD_UNITS = prove
 (`!(r:A ring) a b u u'.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        u IN ring_carrier r /\ u' IN ring_carrier r /\
        ring_mul r a b = ring_1 r /\ ring_mul r u u' = ring_1 r
        ==> ring_mul r (ring_mul r a u) (ring_mul r b u') = ring_1 r`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let TAME_CHARACTER_POW_CYCLOTOMIC = prove
 (`!(k:A ring) p v m f z sg c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_lies_over k (v,m) p /\ 1 <= f /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP f - 1) = ring_of_num k p /\
        sg IN group_carrier(inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m) /\
        (!y. y IN ring_carrier k /\ ring_pow k y p = ring_1 k
             ==> sg y = ring_pow k y c)
        ==> ring_pow (quotient_ring (subring_generated k v) m)
             (tame_character (k,v,m) z sg) ((p EXP f - 1) DIV (p - 1)) =
            ring_of_num (quotient_ring (subring_generated k v) m) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ (v:A->bool) subring_of k /\
    ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m /\
    algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v /\ ~(ring_1 k IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      SIMP_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= p /\ ~(p = 0) /\ ~(p - 1 = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (m:A->bool) /\
    ~(ring_of_num k p = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&p:int` o check (is_forall o concl)) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; int_divides] THEN
      MESON_TAC[INT_MUL_RID];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sg IN group_carrier
           (inertia_group(subfield_generated k {},k) I
              (ring_of_integers k)
              (m INTER ring_carrier(ring_of_integers (k:A ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier
             (inertia_group(subfield_generated k {},k) I
                (ring_of_integers k)
                (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
    ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (sg:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `ze:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k (ze:A) p = ring_1 k /\ ~(ze = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_order k (ring_1 k:A) = p` THEN
      REWRITE_TAC[RING_ORDER_1] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ze:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ze (ring_1 k:A) IN ring_carrier k /\
    ring_sub k ze (ring_1 k:A) IN v /\
    ~(ring_sub k ze (ring_1 k:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0; IN_SUBRING_SUB;
                 IN_SUBRING_1];
    ALL_TAC] THEN
  ABBREV_TAC `la = ring_sub k ze (ring_1 k:A)` THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `ze:A`; `p:num`]
    MLFW_CYCLOTOMIC_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`uu:num->A`; `uu':num->A`] THEN
  DISCH_THEN(LABEL_TAC "uu") THEN
  SUBGOAL_THEN
   `FINITE {j:num | j < p /\ coprime(j,p)} /\
    CARD {j:num | j < p /\ coprime(j,p)} = p - 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < p}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      ASM_SIMP_TAC[GSYM PHI_PRIME] THEN REWRITE_TAC[PHI_ALT] THEN
      AP_TERM_TAC THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k la (p - 1))
               (ring_product k {j | j < p /\ coprime(j,p)} (uu:num->A)) =
    ring_of_num k p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ze:A`; `p:num`]
      RING_PRODUCT_ONE_SUB_PRIMITIVE_ROOTS_PRIME) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_product k {j | j < p /\ coprime(j,p)}
        (\j. ring_mul k (la:A) (uu j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "uu" (MP_TAC o SPEC `j:num`) THEN
      MLFW_ASM_REWRITE_TAC "uu" [] THEN
      SIMP_TAC[];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
        DISCH_TAC THEN USE_THEN "uu" (MP_TAC o SPEC `j:num`) THEN
        MLFW_ASM_REWRITE_TAC "uu" [] THEN ASM_SMT_TAC[subring_of; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CONST; ETA_AX]];
    ALL_TAC] THEN
  ABBREV_TAC
   `U = ring_product k {j | j < p /\ coprime(j,p)} (uu:num->A)` THEN
  ABBREV_TAC
   `U' = ring_product k {j | j < p /\ coprime(j,p)} (uu':num->A)` THEN
  SUBGOAL_THEN `(U:A) IN v /\ (U':A) IN v /\ ring_mul k U U' = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "U'"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[subring_of; SUBSET];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      TRANS_TAC EQ_TRANS
       `ring_product k {j | j < p /\ coprime(j,p)}
          (\j:num. ring_1 k:A)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[RING_PRODUCT_CONST; RING_1; RING_POW_ONE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:A) IN ring_carrier k /\ (U':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k la (p - 1)) U = ring_of_num k p:A`
  (LABEL_TAC "prodU") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(la:A) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 k:A =
      ring_mul k (ring_of_num k p)
        (ring_mul k (ring_pow k (ring_inv k la) (p - 1)) U')`
    SUBST1_TAC THENL
     [USE_THEN "prodU" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MLFW_RING_PROD_UNITS THEN
      ASM_SIMP_TAC[RING_POW; RING_INV; GSYM RING_MUL_POW; FIELD_MUL_RINV;
                   RING_POW_ONE];
      MP_TAC(ISPECL
       [`subring_generated k (v:A->bool)`; `m:A->bool`;
        `ring_of_num k p:A`;
        `ring_mul k (ring_pow k (ring_inv k la) (p - 1)) (U':A)`]
       IN_RING_IDEAL_RMUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (ze:A) =
    ring_1 (quotient_ring (subring_generated k v) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_1] THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ze:A`; `ring_1 k:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_1]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (z:A) ((p EXP f - 1) DIV (p - 1)) IN ring_carrier k /\
    ring_pow k (ring_pow k z ((p EXP f - 1) DIV (p - 1))) (p - 1) =
    ring_of_num k p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_POW_POW; MLFW_EXP_SUB_1]; ALL_TAC] THEN
  ABBREV_TAC `y = ring_pow k (z:A) ((p EXP f - 1) DIV (p - 1))` THEN
  SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow k (y:A) (p - 1) = ring_of_num k p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (subring_generated k v) (U:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    EXISTS_TAC `U':A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (subring_generated k v) (ring_div k y (la:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_POW_UNIT THEN EXISTS_TAC `p - 1` THEN
    ASM_SIMP_TAC[RING_DIV] THEN
    SUBGOAL_THEN `ring_pow k (ring_div k y (la:A)) (p - 1) = U`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    USE_THEN "prodU" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MLFW_FIELD_MUL_INV_CANCEL THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k y (la:A) IN v /\ ring_div k la y IN v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated k v) (ring_div k y (la:A))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`k:A ring`; `y:A`; `la:A`] MLFW_FIELD_INV_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `tame_character (k,v,m) (y:A) sg` THEN CONJ_TAC THENL
   [EXPAND_TAC "y" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TAME_CHARACTER_POW_LEFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `tame_character (k,v,m) (la:A) sg` THEN CONJ_TAC THENL
   [MATCH_MP_TAC QBAR_INERTIA_GROUP_TAME_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "la" THEN MATCH_MP_TAC TAME_CHARACTER_SUB_ONE_EQ_OF_NUM THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MLFW_POW_CANCEL = prove
 (`!(w:A ring) y c n.
        integral_domain w /\ y IN ring_carrier w /\ c IN ring_carrier w /\
        ~(y = ring_0 w) /\ ~(n = 0) /\
        ring_pow w y n = ring_mul w c y
        ==> ring_pow w y (n - 1) = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  MATCH_MP_TAC(ISPECL [`w:A ring`; `y:A`] INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Raynaud's relation for an F-line with a Hopf order, in the setting of     *)
(* fvectschemes.ml (a DVR r in a field w of characteristic 0, p = char Fq    *)
(* irreducible in r and odd, a Teichmueller datum chi): the eigenfunction    *)
(* Y1 of weight 1 of the greatest Hopf order has                             *)
(*   Y1(e0)^(q - 1) = (unit of r) * p^j,  j = sum_(i<f) a_i p^i, a_i <= 1.   *)
(* It comes from the tree's relations Y_(p^i)^p = d_i Y_(p^(i+1)) with       *)
(* d_i | p (FVECT_HOPF_ORDER_POWER_RELATION, _DELTA_DIVIDES).                *)
(* ------------------------------------------------------------------------- *)

let MLFW_POWER_STEP = prove
 (`!(w:A ring) a b c y0 yn pw aj en pn.
        a IN ring_carrier w /\ b IN ring_carrier w /\ c IN ring_carrier w /\
        y0 IN ring_carrier w /\ yn IN ring_carrier w /\
        pw IN ring_carrier w /\
        a = ring_mul w b (ring_pow w pw aj) /\
        ring_pow w yn pn = ring_mul w c (ring_mul w (ring_pow w pw en) y0)
        ==> ring_pow w (ring_mul w a yn) pn =
            ring_mul w (ring_mul w (ring_pow w b pn) c)
                       (ring_mul w (ring_pow w pw (en + aj * pn)) y0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow w (ring_mul w a yn) pn =
    ring_mul w (ring_mul w (ring_pow w b pn) (ring_pow w pw (aj * pn)))
               (ring_mul w c (ring_mul w (ring_pow w pw en) (y0:A)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_MUL; RING_POW_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  SUBGOAL_THEN
   `ring_pow w (b:A) pn IN ring_carrier w /\
    ring_pow w (pw:A) (aj * pn) IN ring_carrier w /\
    ring_pow w (pw:A) en IN ring_carrier w`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow w (b:A) pn`,`x1:A`) THEN
  SPEC_TAC(`ring_pow w (pw:A) (aj * pn)`,`x2:A`) THEN
  SPEC_TAC(`ring_pow w (pw:A) en`,`x3:A`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* A divisor of an irreducible element is a unit or a unit times it.         *)

let MLFW_DIVIDES_IRREDUCIBLE = prove
 (`!(r:A ring) q d.
        integral_domain r /\ ring_irreducible r q /\ ring_divides r d q
        ==> ?un ea. ring_unit r un /\ ea <= 1 /\
                    d = ring_mul r un (ring_pow r q ea)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_irreducible; ring_divides] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:A`; `x:A`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`d:A`; `0`] THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_RID; LE_0];
    MAP_EVERY EXISTS_TAC [`ring_inv r x:A`; `1`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_INV];
      ARITH_TAC;
      UNDISCH_TAC `q:A = ring_mul r d x` THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_POW_1; RING_MUL] THEN
      MP_TAC(ISPECL [`r:A ring`; `x:A`] RING_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_inv r (x:A) IN ring_carrier r` MP_TAC THENL
       [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      SPEC_TAC(`ring_inv r (x:A)`,`xv:A`) THEN GEN_TAC THEN
      DISCH_TAC THEN DISCH_TAC THEN RING_TAC]]);;

let FVECT_HOPF_ORDER_EIGEN_POWER = prove
 (`!(r:A ring) (w:W ring) u (M:V group) m H (Fq:K ring) s e0 chi z f.
        DVR r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!t. t IN group_carrier(galois_group(r,w) u) ==> t y = y)
             ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                       ~(b = ring_0 r) /\ ring_mul w (u b) y = u a) /\
        abelian_group M /\
        (!t. t IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m t) /\
                 IMAGE (m t) (group_carrier M) = group_carrier M) /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M
             ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!t a x. t IN group_carrier(galois_group(r,w) u) /\
                 a IN ring_carrier Fq /\ x IN group_carrier M
                 ==> m t (s a x) = s a (m t x)) /\
        z IN ring_carrier w /\ ring_order w z = ring_char Fq /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        ~(ring_char Fq = 2) /\
        CARD(ring_carrier Fq) = ring_char Fq EXP f /\
        hopf_order (r,w) u M m H
        ==> ?Y1 a un.
              (!t x. t IN group_carrier(galois_group(r,w) u) /\
                     x IN group_carrier M
                     ==> Y1 (m t x) = t (Y1 x)) /\
              (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                     x IN group_carrier M
                     ==> Y1 (s b x) = ring_mul w (u (chi b)) (Y1 x)) /\
              Y1 (group_id M) = ring_0 w /\
              Y1 e0 IN ring_carrier w /\ ~(Y1 e0 = ring_0 w) /\
              (!i. a i <= 1) /\ ring_unit r un /\
              ring_pow w (Y1 e0) (CARD(ring_carrier Fq) - 1) =
              ring_mul w (u un)
                (ring_pow w (u(ring_of_num r (ring_char Fq)))
                   (nsum {i | i < f} (\i. a i * ring_char Fq EXP i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID(r:A ring) /\ integral_domain r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,w) (u:A->W) /\ integral_domain w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= ring_char(Fq:K ring) /\ ~(f = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `ring_char(Fq:K ring)` PRIME_GE_2) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(ring_char(Fq:K ring) = 2)` THEN ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
      ASM_REWRITE_TAC[EXP] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SYM))) THEN
      ASM_REWRITE_TAC[EXP_EQ_1] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `CARD(ring_carrier(Fq:K ring)) = ring_char Fq EXP f` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `!i. i < f
        ==> 1 <= ring_char(Fq:K ring) EXP i /\
            ring_char Fq EXP i <= CARD(ring_carrier Fq) - 1`
  (LABEL_TAC "bnd") THENL
   [REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`; EXP_LT_0] THEN
      UNDISCH_TAC `3 <= ring_char(Fq:K ring)` THEN ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `ring_char(Fq:K ring) EXP f = CARD(ring_carrier Fq)`)) THEN
      MATCH_MP_TAC(ARITH_RULE `a < b ==> a <= b - 1`) THEN
      REWRITE_TAC[LT_EXP] THEN
      UNDISCH_TAC `3 <= ring_char(Fq:K ring)` THEN
      UNDISCH_TAC `(i:num) < f` THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `H:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `z:W`] FVECT_HOPF_ORDER_EXTREMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Smin:(V->W)->bool`
    (X_CHOOSE_THEN `Smax:(V->W)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_unit r (ring_of_num r (CARD(ring_carrier(Fq:K ring)) - 1):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_UNIT_OF_NUM THEN EXISTS_TAC `ring_char(Fq:K ring)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `ring_char(Fq:K ring) EXP f = CARD(ring_carrier Fq)`)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_char(Fq:K ring) divides 1` MP_TAC THENL
     [SUBGOAL_THEN `1 = ring_char(Fq:K ring) EXP f -
                        (ring_char Fq EXP f - 1)` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 = n - (n - 1)`) THEN
        REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_0];
        MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
      ASM_SMT_TAC[DIVIDES_ONE; PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_inv r (ring_of_num r (CARD(ring_carrier(Fq:K ring)) - 1)):A)
    IN ring_carrier r /\
    ring_mul r (ring_inv r (ring_of_num r (CARD(ring_carrier Fq) - 1)))
               (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM; RING_MUL_LINV]; ALL_TAC] THEN
  ABBREV_TAC
   `c:A = ring_inv r (ring_of_num r (CARD(ring_carrier(Fq:K ring)) - 1))` THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `Smax:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`]
    FVECT_HOPF_ORDER_GENERATOR_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Yf:num->V->W` (LABEL_TAC "Yf")) THEN
  SUBGOAL_THEN
   `!i. i < f
        ==> ?dl un ea.
              dl IN ring_carrier r /\ ring_unit r un /\ ea <= 1 /\
              dl:A = ring_mul r un
                      (ring_pow r (ring_of_num r (ring_char(Fq:K ring))) ea) /\
              !x. x IN group_carrier M
                  ==> ring_pow w ((Yf:num->V->W) (ring_char Fq EXP i) x)
                                 (ring_char Fq) =
                      ring_mul w ((u:A->W) dl)
                        (Yf (ring_char Fq EXP ((i + 1) MOD f)) x)`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `Smax:(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Yf:num->V->W`;
                   `f:num`; `i:num`] FVECT_HOPF_ORDER_POWER_RELATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dl:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `Smax:(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Yf:num->V->W`;
                   `f:num`; `i:num`; `dl:A`]
      FVECT_HOPF_ORDER_DELTA_DIVIDES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_of_num r (ring_char(Fq:K ring)):A`;
                   `dl:A`] MLFW_DIVIDES_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `un:A` (X_CHOOSE_THEN `ea:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (ASSUME_TAC o SYM))))) THEN
    MAP_EVERY EXISTS_TAC [`dl:A`; `un:A`; `ea:num`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `dl:num->A` (X_CHOOSE_THEN `un:num->A`
     (X_CHOOSE_THEN `ea:num->num` (LABEL_TAC "rel"))))] THEN
  SUBGOAL_THEN `1 <= CARD(ring_carrier(Fq:K ring)) - 1` ASSUME_TAC THENL
   [USE_THEN "bnd" (MP_TAC o SPEC `0`) THEN
    MLFW_ASM_REWRITE_TAC "bnd" [LT_NZ; EXP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(Fq:K ring) EXP f = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN
    UNDISCH_TAC `3 <= ring_char(Fq:K ring)` THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "Yf" (MP_TAC o SPEC `1`) THEN
  MLFW_ASM_REWRITE_TAC "Yf" [LE_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eig1")
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!i. (Yf:num->V->W) (ring_char(Fq:K ring) EXP (i MOD f)) e0
        IN ring_carrier w`
  (LABEL_TAC "ycar") THENL
   [X_GEN_TAC `i:num` THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                          `m:(W->W)->V->V`; `Smax:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "Yf" (MP_TAC o SPEC `ring_char(Fq:K ring) EXP (i MOD f)`) THEN
    ANTS_TAC THENL
     [USE_THEN "bnd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Yf:num->V->W) 1 e0 IN ring_carrier w` ASSUME_TAC THENL
   [USE_THEN "ycar" (MP_TAC o SPEC `0`) THEN REWRITE_TAC[MOD_0; EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A->W) (ring_of_num r (ring_char(Fq:K ring))) IN ring_carrier w /\
    (!x. x IN ring_carrier r ==> u x IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < f
        ==> (dl:num->A) j IN ring_carrier r /\
            (un:num->A) j IN ring_carrier r /\
            ring_unit r (un j) /\ (ea:num->num) j <= 1 /\
            (u:A->W) (dl j) IN ring_carrier w /\
            u (un j) IN ring_carrier w /\
            ring_mul w (u (un j))
              (ring_pow w (u (ring_of_num r (ring_char(Fq:K ring)))) (ea j)) =
            u (dl j)`
  (LABEL_TAC "dlf") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `j:num`) THEN
    MLFW_ASM_REWRITE_TAC "rel" [] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(r,w) (u:A->W)`);
      MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n <= f
        ==> ?un0. ring_unit r un0 /\
                  ring_pow w ((Yf:num->V->W)
                                (ring_char(Fq:K ring) EXP ((f - n) MOD f)) e0)
                             (ring_char Fq EXP n) =
                  ring_mul w ((u:A->W) un0)
                   (ring_mul w
                     (ring_pow w (u (ring_of_num r (ring_char Fq)))
                        (nsum {i | i < n}
                              (\i. (ea:num->num) (f - 1 - i) *
                                   ring_char Fq EXP i)))
                     (Yf 1 e0))`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LE_0; SUB_0; MOD_REFL; EXP; NSUM_CLAUSES_NUMSEG_LT;
                  ring_pow] THEN
      EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_UNIT_1] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r,w) (u:A->W)`)] THEN
      ASM_SIMP_TAC[RING_POW_1; RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `SUC n <= f` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `un0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `f - SUC n < f /\ f - SUC n + 1 = f - n`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `SUC n <= f` THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "dlf" (MP_TAC o SPEC `f - SUC n`) THEN
    MLFW_ASM_REWRITE_TAC "dlf" [] THEN STRIP_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `f - SUC n`) THEN
    MLFW_ASM_REWRITE_TAC "rel" [] THEN
    DISCH_THEN(MP_TAC o SPEC `e0:V` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ycar" (MP_TAC o SPEC `f - SUC n`) THEN
    USE_THEN "ycar" (MP_TAC o SPEC `f - n`) THEN
    MLFW_ASM_SIMP_TAC "ycar" [MOD_LT] THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check
     (fun th -> concl th = `ring_unit r (un0:A)`)) THEN
    EXISTS_TAC
     `ring_mul r (ring_pow r ((un:num->A) (f - SUC n))
                             (ring_char(Fq:K ring) EXP n)) un0` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_POW]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_pow w
        (ring_mul w ((u:A->W) ((dl:num->A) (f - SUC n)))
           ((Yf:num->V->W) (ring_char(Fq:K ring) EXP ((f - n) MOD f)) e0))
        (ring_char Fq EXP n)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXP] THEN ASM_SIMP_TAC[MOD_LT; RING_POW_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul w
        (ring_mul w (ring_pow w ((u:A->W) ((un:num->A) (f - SUC n)))
                                (ring_char(Fq:K ring) EXP n)) (u un0))
        (ring_mul w
           (ring_pow w (u (ring_of_num r (ring_char Fq)))
              (nsum {i | i < n}
                    (\i. (ea:num->num) (f - 1 - i) * ring_char Fq EXP i) +
               ea (f - SUC n) * ring_char Fq EXP n))
           ((Yf:num->V->W) 1 e0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MLFW_POWER_STEP THEN ASM_SIMP_TAC[];
      REWRITE_TAC[NSUM_CLAUSES_NUMSEG_LT;
                  ARITH_RULE `f - 1 - n = f - SUC n`] THEN
      ASM_SIMP_TAC[RING_POW;
        MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(r,w) (u:A->W)`);
        MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(r,w) (u:A->W)`)]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:num`) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL; MOD_0; EXP] THEN
  DISCH_THEN(X_CHOOSE_THEN `un1:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "pw"))) THEN
  MAP_EVERY EXISTS_TAC
   [`(Yf:num->V->W) 1`; `\i. (ea:num->num) (f - 1 - i)`; `un1:A`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:W->W`; `x:V`] THEN STRIP_TAC THEN
    MATCH_MP_TAC HOPF_ORDER_EQUIVARIANT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                          `Smax:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`b:K`; `x:V`] THEN STRIP_TAC THEN
    USE_THEN "eig1" (MP_TAC o SPECL [`b:K`; `x:V`]) THEN
    MLFW_ASM_SIMP_TAC "eig1" [RING_POW_1];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN
    USE_THEN "dlf" (MP_TAC o SPEC `f - 1 - i`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `~(f = 0)` THEN ARITH_TAC; SIMP_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MLFW_POW_CANCEL THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `ring_char(Fq:K ring) EXP f = CARD(ring_carrier Fq)`)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check
     (fun th -> concl th = `ring_unit r (un1:A)`)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; GSYM RING_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* At a place (v,m) of k over p (k algebraically closed of characteristic 0, *)
(* Galois over its prime field): the basic facts in one statement, the       *)
(* residue map as a homomorphism in the operations of k, and the             *)
(* Teichmueller datum of a finite field with PRESCRIBED residues.            *)
(* ------------------------------------------------------------------------- *)

let MLFW_PLACE = prove
 (`!(k:A ring) p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_lies_over k (v,m) p
        ==> field k /\ valuation_subring k v /\
            maximal_ideal (subring_generated k v) m /\
            (!n. ring_of_int k n IN m <=> &p divides n) /\
            v subring_of k /\ ring_carrier(subring_generated k v) = v /\
            ring_ideal (subring_generated k v) m /\
            algebraic_extension(subfield_generated k {},k) I /\
            m SUBSET v /\ ~(ring_1 k IN m) /\
            field(quotient_ring (subring_generated k v) m) /\
            ring_char(quotient_ring (subring_generated k v) m) = p /\
            ring_of_num k p IN m /\ ~(ring_of_num k p = ring_0 k) /\
            group_carrier
             (inertia_group(subfield_generated k {},k) I
                (ring_of_integers k)
                (m INTER ring_carrier(ring_of_integers k))) =
            group_carrier
             (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ (v:A->bool) subring_of k /\
    ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m /\
    algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v /\ ~(ring_1 k IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      SIMP_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (m:A->bool) /\
    ~(ring_of_num k p = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&p:int` o check (is_forall o concl)) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; int_divides] THEN
      MESON_TAC[INT_MUL_RID];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated k v) (m:A->bool)) = p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
  MATCH_MP_TAC QBAR_INERTIA_GROUP_SUBRING_EQ THEN ASM_REWRITE_TAC[]);;

let MLFW_COSET_CLAUSES = prove
 (`!(k:A ring) v m.
        v subring_of k /\ ring_ideal (subring_generated k v) m
        ==> (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m (ring_add k x y) =
                       ring_add (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x)
                         (ring_coset (subring_generated k v) m y)) /\
            (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m (ring_mul k x y) =
                       ring_mul (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x)
                         (ring_coset (subring_generated k v) m y)) /\
            (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m (ring_sub k x y) =
                       ring_sub (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x)
                         (ring_coset (subring_generated k v) m y)) /\
            (!x n. x IN v
                   ==> ring_coset (subring_generated k v) m (ring_pow k x n) =
                       ring_pow (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x) n) /\
            ring_coset (subring_generated k v) m (ring_1 k) =
            ring_1 (quotient_ring (subring_generated k v) m) /\
            ring_coset (subring_generated k v) m (ring_0 k) =
            ring_0 (quotient_ring (subring_generated k v) m) /\
            (!x. x IN v
                 ==> ring_coset (subring_generated k v) m x IN
                     ring_carrier(quotient_ring (subring_generated k v) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

let MLFW_FIELD_MUL_INV_CANCEL2 = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_mul f (ring_mul f a b) (ring_inv f b) = a`,
  FIELD_TAC);;

let MLFW_FIELD_MUL_DIV_CANCEL = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_div f (ring_mul f a b) b = a`,
  FIELD_TAC);;

(* The Teichmueller datum of DVR_TEICHMULLER_DATUM (raynaud.ml) with the     *)
(* residues of chi prescribed by a homomorphism io of Fq into the residue    *)
(* field of the place: chi(a) is the root of unity of order prime to p with  *)
(* residue io(a); it lies in the inertia ring d = v INTER Fix(inertia).      *)

let QBAR_TEICHMULLER_DATUM_RESIDUE = prove
 (`!(k:A ring) p v m d (Fq:K ring) io.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_lies_over k (v,m) p /\
        d = v INTER
            fixed_field k
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m)) /\
        field Fq /\ FINITE(ring_carrier Fq) /\ ring_char Fq = p /\
        ring_homomorphism(Fq,quotient_ring (subring_generated k v) m) io
        ==> ?chi:K->A.
              (!a. a IN ring_carrier Fq
                   ==> chi a IN ring_carrier(subring_generated k d)) /\
              (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
                     ==> chi(ring_mul Fq a b) =
                         ring_mul (subring_generated k d) (chi a) (chi b)) /\
              chi(ring_1 Fq) = ring_1 (subring_generated k d) /\
              chi(ring_0 Fq) = ring_0 (subring_generated k d) /\
              (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                     ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
                     ==> a = b) /\
              (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
                     ==> ring_divides (subring_generated k d)
                           (ring_of_num (subring_generated k d)
                                        (ring_char Fq))
                           (ring_sub (subring_generated k d)
                              (chi(ring_add Fq a b))
                              (ring_add (subring_generated k d)
                                 (chi a) (chi b)))) /\
              (!a. a IN ring_carrier Fq
                   ==> ring_coset (subring_generated k v) m (chi a) = io a)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `d:A->bool =
    v INTER
    fixed_field (k:A ring)
     (group_carrier
       (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m))` THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `d = v INTER
        fixed_field k
         (group_carrier
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v) (m:A->bool)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    MLFW_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_DVR_DATUM_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':A->bool`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `d':A->bool = d` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:A->bool`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    MLFW_COSET_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `RK = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated k v) (m:A->bool)` THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k d) = (d:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(p EXP e - 1 = 0) /\ ~(p divides (p EXP e - 1)) /\ 2 <= p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `2 <= q ==> ~(q - 1 = 0)`) THEN
      MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> 2 <= x`) THEN
      REWRITE_TAC[EXP_EQ_0; EXP_EQ_1] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(e = 0)` THEN ARITH_TAC;
      DISCH_TAC THEN
      MP_TAC(SPECL [`p:num`; `p EXP e - 1`; `1`] DIVIDES_ADD_REVR) THEN
      ASM_REWRITE_TAC[DIVIDES_ONE] THEN
      SUBGOAL_THEN `p EXP e - 1 + 1 = p EXP e` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = n`) THEN
        ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
        ASM_SIMP_TAC[DIVIDES_REXP; DIVIDES_REFL] THEN
        ASM_SMT_TAC[PRIME_1]];
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p EXP e - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `zr:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k (zr:A) (p EXP e - 1) = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(zr:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `p EXP e - 1`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain(subring_generated k (v:A->bool)) /\
    prime_ideal (subring_generated k v) (m:A->bool) /\
    ring_order (subring_generated k v) (zr:A) = p EXP e - 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; MAXIMAL_IMP_PRIME_IDEAL;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_ORDER_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq
        ==> (io:K->A->bool) a IN ring_carrier RK`
  (LABEL_TAC "ioc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `Fq:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN v /\ y IN v /\
          ring_pow k x (p EXP e - 1) = ring_1 k /\
          ring_pow k y (p EXP e - 1) = ring_1 k /\
          (cs:A->A->bool) x = cs y
          ==> x = y`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ROOT_OF_UNITY_COSET_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated k (v:A->bool)`; `m:A->bool`; `p EXP e - 1`] THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED;
                    CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN v /\ (cs:A->A->bool) x = ring_0 RK ==> x IN m`
  (LABEL_TAC "csm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `x:A`]
      RING_COSET_EQ_IDEAL) THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      QUOTIENT_RING_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ?y. a IN ring_carrier Fq
            ==> y IN d /\ (cs:A->A->bool) y = (io:K->A->bool) a /\
                (a = ring_0 Fq ==> y = ring_0 k) /\
                (~(a = ring_0 Fq)
                 ==> ring_pow k y (p EXP e - 1) = ring_1 k)`
  MP_TAC THENL
   [X_GEN_TAC `a:K` THEN
    ASM_CASES_TAC `(a:K) IN ring_carrier Fq` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `a:K = ring_0 Fq` THENL
     [EXISTS_TAC `ring_0 k:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[IN_SUBRING_0; RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `p EXP e - 1`; `zr:A`; `(io:K->A->bool) a`]
      RING_ROOT_OF_UNITY_COSET_LIFT) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Fq:K ring`; `RK:(A->bool) ring`; `io:K->A->bool`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:K`; `p EXP e - 1`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`Fq:K ring`; `a:K`] FINITE_FIELD_POW_CARD_SUB_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_pow k (zr:A) j` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow k (ring_pow k (zr:A) j) (p EXP e - 1) = ring_1 k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC th THEN EXISTS_TAC `p EXP e - 1`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `chi:K->A` THEN DISCH_THEN(LABEL_TAC "chi") THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq
        ==> (chi:K->A) a IN d /\ chi a IN v /\ chi a IN ring_carrier k /\
            (cs:A->A->bool) (chi a) = (io:K->A->bool) a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "chi" (MP_TAC o SPEC `a:K`) THEN
    MLFW_ASM_REWRITE_TAC "chi" [] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier Fq /\ ~(a = ring_0 Fq)
         ==> ring_pow k ((chi:K->A) a) (p EXP e - 1) = ring_1 k) /\
    chi (ring_0 Fq) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:K` THEN STRIP_TAC THEN
      USE_THEN "chi" (MP_TAC o SPEC `a:K`) THEN
      MLFW_ASM_REWRITE_TAC "chi" [] THEN
      SIMP_TAC[];
      USE_THEN "chi" (MP_TAC o SPEC `ring_0 Fq:K`) THEN
      REWRITE_TAC[RING_0] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `chi:K->A` THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `a:K = ring_0 Fq` THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `b:K = ring_0 Fq` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; IN_SUBRING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL_POW; RING_MUL_LID;
                 RING_1;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(Fq,RK) (io:K->A->bool)`)];
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_1; IN_SUBRING_1; RING_POW_ONE; FIELD_NONTRIVIAL;
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(Fq,RK) (io:K->A->bool)`)];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `RK:(A->bool) ring`; `io:K->A->bool`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k ((chi:K->A) (ring_add Fq a b))
                 (ring_add k (chi a) (chi b)) IN d`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_ADD; RING_ADD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    USE_THEN "csm" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_ADD; RING_ADD; RING_SUB_REFL;
                 MATCH_MP RING_HOMOMORPHISM_ADD
                  (ASSUME `ring_homomorphism(Fq,RK) (io:K->A->bool)`)];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Raynaud's exponents at e = 1 for an F-line (C4 (b)). Let M be a module    *)
(* flat over the inertia ring of the place (v,m) of k over p odd,            *)
(* and a line over a finite field Fq with p^f elements, commuting with the   *)
(* inertia action. For EVERY homomorphism io of Fq into the residue field    *)
(* and z^(p^f - 1) = p there are digits a_i <= 1 such that t IN inertia acts *)
(* on M by scalars c with io(c) = (tame character of z at t)^j, j = sum a_i  *)
(* p^i. Proof: Y1(e0)^(q - 1) = unit * p^j (FVECT_HOPF_ORDER_EIGEN_POWER     *)
(* with the Teichmueller datum of io), so Y1(e0) / z^j is a unit of v, and   *)
(* t(Y1(e0)) = chi(c) Y1(e0) by equivariance.                                *)
(* ------------------------------------------------------------------------- *)

let MLFW_TAME_CHARACTER_LINE = prove
 (`!(k:A ring) p v m d (M:V group) act (Fq:K ring) s e0 io z f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        d = v INTER
            fixed_field k
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m)) /\
        flat_galois_module (subring_generated k d,k) (\x. x) M act /\
        field Fq /\ FINITE(ring_carrier Fq) /\ ring_char Fq = p /\
        CARD(ring_carrier Fq) = p EXP f /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M
             ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!t a x. t IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                 a IN ring_carrier Fq /\ x IN group_carrier M
                 ==> act t (s a x) = s a (act t x)) /\
        ring_homomorphism(Fq,quotient_ring (subring_generated k v) m) io /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP f - 1) = ring_of_num k p
        ==> ?a. (!i. a i <= 1) /\
                !t c. t IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                      c IN ring_carrier Fq /\ act t e0 = s c e0
                      ==> io c =
                          ring_pow (quotient_ring (subring_generated k v) m)
                            (tame_character (k,v,m) z t)
                            (nsum {i | i < f} (\i. a i * p EXP i))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `d:A->bool =
    v INTER
    fixed_field (k:A ring)
     (group_carrier
       (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m))` THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `d = v INTER
        fixed_field k
         (group_carrier
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v) (m:A->bool)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    MLFW_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `d:A->bool`;
                 `Fq:K ring`; `io:K->A->bool`]
    QBAR_TEICHMULLER_DATUM_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:K->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_RAYNAUD_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d':A->bool`; `mr:A->bool`; `P:(A->A)->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `d':A->bool = d` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:A->bool`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_DVR_DATUM_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d'':A->bool`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `d'':A->bool = d` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:A->bool`))) THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated k d,k) (\x:A. x) /\
    ring_homomorphism(subring_generated k d,k) (\x:A. x) /\
    ring_carrier(subring_generated k d) = (d:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_INCLUSION;
                 CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(M:V group)) /\ abelian_group M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`;
      `M:V group`; `act:(A->A)->V->V`]
     FLAT_GALOIS_MODULE_FINITE_ABELIAN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> group_homomorphism (M,M) ((act:(A->A)->V->V) t) /\
            IMAGE (act t) (group_carrier M) = group_carrier M`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC FLAT_GALOIS_MODULE_ACTION_AUTOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`;
                 `M:V group`; `act:(A->A)->V->V`]
    HOPF_ORDER_FLAT_GALOIS_MODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `H:(V->A)->bool`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `zw:A` STRIP_ASSUME_TAC o check
    (is_exists o concl)) THEN
  MP_TAC(ISPECL
   [`subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`; `M:V group`;
    `act:(A->A)->V->V`; `H:(V->A)->bool`; `Fq:K ring`; `s:K->V->V`;
    `e0:V`; `chi:K->A`; `zw:A`; `f:num`] FVECT_HOPF_ORDER_EIGEN_POWER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y1:V->A` (X_CHOOSE_THEN `a:num->num`
   (X_CHOOSE_THEN `un:A` (CONJUNCTS_THEN2 (LABEL_TAC "eqv")
     (CONJUNCTS_THEN2 (LABEL_TAC "eig") STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `a:num->num` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = nsum {i | i < f} (\i. (a:num->num) i * p EXP i)` THEN
  SUBGOAL_THEN `~(f = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_REWRITE_TAC[EXP] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SYM))) THEN
    ASM_REWRITE_TAC[EXP_EQ_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP f - 1 = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `2 <= q ==> ~(q - 1 = 0)`) THEN
    MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> 2 <= x`) THEN
    REWRITE_TAC[EXP_EQ_0; EXP_EQ_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(f = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated k v) (un:A) /\ un IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (subring_generated k d) (un:A)` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[SUBSET; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow k (z:A) (p EXP f - 1) = ring_of_num k p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_pow k (z:A) j) (p EXP f - 1) =
    ring_pow k (ring_of_num k p) j`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (z:A) j IN ring_carrier k /\ ~(ring_pow k z j = ring_0 k) /\
    ring_pow k (ring_of_num k p:A) j IN ring_carrier k /\
    ~(ring_pow k (ring_of_num k p:A) j = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated k v)
     (ring_div k ((Y1:V->A) e0) (ring_pow k (z:A) j))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_POW_UNIT THEN
    EXISTS_TAC `p EXP f - 1` THEN ASM_SIMP_TAC[RING_DIV] THEN
    SUBGOAL_THEN
     `ring_pow k (ring_div k ((Y1:V->A) e0) (ring_pow k (z:A) j))
                 (p EXP f - 1) = un`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    MATCH_MP_TAC MLFW_FIELD_MUL_INV_CANCEL2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k ((Y1:V->A) e0) (ring_pow k (z:A) j) IN v /\
    ring_div k (ring_pow k z j) (Y1 e0) IN v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated k v)
       (ring_div k ((Y1:V->A) e0) (ring_pow k (z:A) j))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`k:A ring`; `(Y1:V->A) e0`; `ring_pow k (z:A) j`]
      MLFW_FIELD_INV_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:A->A`; `c:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:A->A) IN group_carrier(galois_group(subring_generated k d,k) (\x. x))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,k) (t:A->A) /\ t permutes ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      UNDISCH_TAC
       `(t:A->A) IN
        group_carrier(galois_group(subring_generated k d,k) (\x. x))` THEN
      SIMP_TAC[IN_GALOIS_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c:K = ring_0 Fq)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `M:V group`; `s:K->V->V`; `e0:V`]
      FVECT_LINE_COORDINATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `e0:V` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:A->A) ((Y1:V->A) e0) = ring_0 k` ASSUME_TAC THENL
     [USE_THEN "eqv" (MP_TAC o SPECL [`t:A->A`; `e0:V`]) THEN
      MLFW_ASM_REWRITE_TAC "eqv" [] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(Y1:V->A) e0`; `ring_0 k:A`] o
      MATCH_MP PERMUTES_INJECTIVE) THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(k,k) (t:A->A)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A->A) ((Y1:V->A) e0) = ring_mul k ((chi:K->A) c) (Y1 e0)`
  ASSUME_TAC THENL
   [USE_THEN "eqv" (MP_TAC o SPECL [`t:A->A`; `e0:V`]) THEN
    MLFW_ASM_REWRITE_TAC "eqv" [] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "eig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:K->A) c IN v /\ chi c IN ring_carrier k /\
    ring_coset (subring_generated k v) m (chi c) = (io:K->A->bool) c`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(chi:K->A) c IN d` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[SUBSET; subring_of];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `tame_character (k,v,m) ((Y1:V->A) e0) (t:A->A)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tame_character] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div k (ring_mul k ((chi:K->A) c) ((Y1:V->A) e0)) (Y1 e0) = chi c`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLFW_FIELD_MUL_DIV_CANCEL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `tame_character (k,v,m) (ring_pow k (z:A) j) (t:A->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QBAR_INERTIA_GROUP_TAME_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TAME_CHARACTER_POW_LEFT THEN ASM_REWRITE_TAC[]]);;

let FVECT_HOPF_ORDER_TAME_CHARACTER = prove
 (`!(k:A ring) p v m (M:V group) act (Fq:K ring) s e0 io z f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        flat_galois_module
         (subring_generated k
           (v INTER
            fixed_field k
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m))),k) (\x. x) M act /\
        field Fq /\ FINITE(ring_carrier Fq) /\ ring_char Fq = p /\
        CARD(ring_carrier Fq) = p EXP f /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M
             ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!t a x. t IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                 a IN ring_carrier Fq /\ x IN group_carrier M
                 ==> act t (s a x) = s a (act t x)) /\
        ring_homomorphism(Fq,quotient_ring (subring_generated k v) m) io /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP f - 1) = ring_of_num k p
        ==> ?a. (!i. a i <= 1) /\
                !t c. t IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                      c IN ring_carrier Fq /\ act t e0 = s c e0
                      ==> io c =
                          ring_pow (quotient_ring (subring_generated k v) m)
                            (tame_character (k,v,m) z t)
                            (nsum {i | i < f} (\i. a i * p EXP i))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
    `v INTER
     fixed_field k
      (group_carrier
        (inertia_group(subfield_generated k {},k) I
           (subring_generated (k:A ring) v) m))`;
    `M:V group`; `act:(A->A)->V->V`; `Fq:K ring`; `s:K->V->V`; `e0:V`;
    `io:K->A->bool`; `z:A`; `f:num`] MLFW_TAME_CHARACTER_LINE) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A simple module is a line (C4 (a)). Let G act by automorphisms on a       *)
(* finite abelian group M of exponent p with no stable subgroups other than  *)
(* 1 and M, and let P be a normal subgroup of G that contains the            *)
(* commutators and acts with p-power orders (wild inertia). Then P acts      *)
(* trivially, the action is commutative, and M is a line over a finite field *)
(* Fe of endomorphisms commuting with G (GROUP_BICOMMUTANT_FIELD_LINE). This *)
(* is the argument inside the tree's GROUP_ACTION_LINE_QUOTIENT (raynaud.ml) *)
(* for a given simple M instead of a suitable quotient.                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SIMPLE_FIELD_LINE = prove
 (`!(G:A group) (M:V group) (act:A->V->V) P p.
        abelian_group M /\ FINITE(group_carrier M) /\
        ~(group_carrier M = {group_id M}) /\ prime p /\
        (!x. x IN group_carrier M ==> group_pow M x p = group_id M) /\
        group_action G (group_carrier M) act /\
        (!t. t IN group_carrier G ==> group_homomorphism(M,M) (act t)) /\
        P subgroup_of G /\
        (!t h. t IN group_carrier G /\ h IN P
               ==> group_mul G (group_mul G t h) (group_inv G t) IN P) /\
        (!h t. h IN group_carrier G /\ t IN group_carrier G
               ==> group_mul G (group_mul G h t)
                     (group_mul G (group_inv G h) (group_inv G t)) IN P) /\
        (!h. h IN P
             ==> ?a. !x. x IN group_carrier M
                         ==> act (group_pow G h (p EXP a)) x = x) /\
        (!U. U subgroup_of M /\
             (!t x. t IN group_carrier G /\ x IN U ==> act t x IN U)
             ==> U = {group_id M} \/ U = group_carrier M)
        ==> ?Fe:(V->V) ring.
              field Fe /\ FINITE(ring_carrier Fe) /\ ring_char Fe = p /\
              (!a x. a IN ring_carrier Fe /\ x IN group_carrier M
                     ==> a x IN group_carrier M) /\
              (!a x y. a IN ring_carrier Fe /\ x IN group_carrier M /\
                       y IN group_carrier M
                       ==> a(group_mul M x y) = group_mul M (a x) (a y)) /\
              (!a b x. a IN ring_carrier Fe /\ b IN ring_carrier Fe /\
                       x IN group_carrier M
                       ==> ring_add Fe a b x = group_mul M (a x) (b x)) /\
              (!a b x. a IN ring_carrier Fe /\ b IN ring_carrier Fe /\
                       x IN group_carrier M
                       ==> ring_mul Fe a b x = a(b x)) /\
              (!x. x IN group_carrier M ==> ring_1 Fe x = x) /\
              (!e0 x. e0 IN group_carrier M /\ ~(e0 = group_id M) /\
                      x IN group_carrier M
                      ==> ?c. c IN ring_carrier Fe /\ x = c e0) /\
              (!t a x. t IN group_carrier G /\ a IN ring_carrier Fe /\
                       x IN group_carrier M
                       ==> act t (a x) = a (act t x))`,
  INTRO_TAC
   "!G M act P p; ab fin nt pr exp act hom Psub Pnorm Pcomm Ppow irr" THEN
  SUBGOAL_THEN `!h:A. h IN P ==> h IN group_carrier G` (LABEL_TAC "PG") THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> (act:A->V->V) t (group_id M) = group_id M /\
            (!x. x IN group_carrier M ==> act t x IN group_carrier M) /\
            (!x. x IN group_carrier M
                 ==> act t (group_inv M x) = group_inv M (act t x)) /\
            (!x y. x IN group_carrier M /\ y IN group_carrier M
                   ==> act t (group_mul M x y) =
                       group_mul M (act t x) (act t y))`
  (LABEL_TAC "homf") THENL
   [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPEC `t:A`) THEN
    MLFW_ASM_REWRITE_TAC "hom" [] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. CARD(group_carrier(M:V group)) = p EXP j`
  (X_CHOOSE_TAC `j:num`) THENL
   [MP_TAC(ISPECL [`M:V group`; `p:num`] FINITE_PGROUP_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[PGROUP_SING] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:V group`; `x:V`; `p:num`] GROUP_POW_EQ_ID) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `group_element_order M (x:V)` o
      CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[EXP];
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `group_carrier(M:V group)` CARD_LE_1) THEN
    ASM_REWRITE_TAC[EXP; LE_REFL] THEN
    MP_TAC(ISPEC `M:V group` GROUP_ID) THEN
    USE_THEN "nt" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p divides CARD(group_carrier M DELETE group_id (M:V group)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_DELETE; GROUP_ID] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p EXP j - 1`; `1`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[DIVIDES_ONE] THEN
    SUBGOAL_THEN `p EXP j - 1 + 1 = p EXP j` SUBST1_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = n`) THEN
      ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
      ASM_SIMP_TAC[DIVIDES_REXP; DIVIDES_REFL] THEN ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x0. x0 IN group_carrier M /\ ~(x0 = group_id M) /\
         !h. h IN P ==> (act:A->V->V) h x0 = x0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G:A group`; `group_carrier M DELETE group_id (M:V group)`;
      `act:A->V->V`; `P:A->bool`; `p:num`]
     GROUP_ACTION_PRIME_POWER_ORDER_FIXPOINT) THEN
    REWRITE_TAC[IN_DELETE] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_DELETE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
        EXISTS_TAC `group_carrier(M:V group)` THEN
        ASM_REWRITE_TAC[DELETE_SUBSET; IN_DELETE] THEN
        MAP_EVERY X_GEN_TAC [`t:A`; `x:V`] THEN STRIP_TAC THEN
        CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_TAC THEN UNDISCH_TAC `~(x = group_id (M:V group))` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `group_carrier(M:V group)`;
                       `act:A->V->V`; `t:A`; `x:V`] GROUP_ACTION_LINV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[GROUP_INV];
        X_GEN_TAC `h:A` THEN DISCH_TAC THEN
        USE_THEN "Ppow" (MP_TAC o SPEC `h:A`) THEN
        MLFW_ASM_REWRITE_TAC "Ppow" [] THEN
        MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h x. h IN P /\ x IN group_carrier M ==> (act:A->V->V) h x = x`
  (LABEL_TAC "Ptriv") THENL
   [USE_THEN "irr" (MP_TAC o SPEC
     `{x | x IN group_carrier M /\
           !h. h IN P ==> (act:A->V->V) h x = x}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
        ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`t:A`; `x:V`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `h:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G (group_inv G t) h) (t:A) IN P`
      ASSUME_TAC THENL
       [USE_THEN "Pnorm" (MP_TAC o SPECL [`group_inv G (t:A)`; `h:A`]) THEN
        REWRITE_TAC[MATCH_MP GROUP_INV_INV
                    (ASSUME `(t:A) IN group_carrier G`)] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G h (t:A) =
        group_mul G t (group_mul G (group_mul G (group_inv G t) h) t)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
                     GROUP_MUL_RINV; GROUP_MUL_LID];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(act:A->V->V) (group_mul G h t) x` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ACTION_MUL THEN
        EXISTS_TAC `group_carrier(M:V group)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
        (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
      TRANS_TAC EQ_TRANS
       `(act:A->V->V) t
          (act (group_mul G (group_mul G (group_inv G t) h) t) x)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ACTION_MUL THEN
        EXISTS_TAC `group_carrier(M:V group)` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [UNDISCH_TAC `~(x0 = group_id (M:V group))` THEN
      POP_ASSUM MP_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_SMT_TAC[];
      POP_ASSUM MP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t h x. t IN group_carrier G /\ h IN group_carrier G /\
            x IN group_carrier M
            ==> (act:A->V->V) t (act h x) = act h (act t x)`
  (LABEL_TAC "gcomm") THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `c = group_mul G (group_mul G t h)
            (group_mul G (group_inv G t) (group_inv G (h:A)))` THEN
    SUBGOAL_THEN `(c:A) IN P` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN USE_THEN "Pcomm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G t (h:A) = group_mul G c (group_mul G h t)`
    ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `c:A`)) THEN
      ASM_SIMP_TAC[GSYM GROUP_INV_MUL] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(act:A->V->V) (group_mul G t h) x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ACTION_MUL THEN
      EXISTS_TAC `group_carrier(M:V group)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
    TRANS_TAC EQ_TRANS
     `(act:A->V->V) c (act (group_mul G h t) x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ACTION_MUL THEN
      EXISTS_TAC `group_carrier(M:V group)` THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(act:A->V->V) (group_mul G h t) x` THEN
    CONJ_TAC THENL
     [USE_THEN "Ptriv" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
      ASM_MESON_TAC[GROUP_MUL];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ACTION_MUL THEN
      EXISTS_TAC `group_carrier(M:V group)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:V group`;
                 `IMAGE (act:A->V->V) (group_carrier G)`; `p:num`]
    GROUP_BICOMMUTANT_FIELD_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `t:A` THEN DISCH_TAC THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      USE_THEN "gcomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `U:V->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
      USE_THEN "irr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Fe:(V->V) ring` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fcomm")))))))))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `a:V->V`; `x:V`] THEN STRIP_TAC THEN
  USE_THEN "fcomm" (MP_TAC o SPECL
   [`(act:A->V->V) t`; `a:V->V`; `x:V`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

(* The datum of the inertia ring d = v INTER Fix(inertia) at a place over p  *)
(* in the form used below (from QBAR_RAYNAUD_DATUM and                       *)
(* QBAR_INERTIA_DVR_DATUM_FIXED of raynaud.ml): the Galois group of k over   *)
(* d is the inertia group, and P is the wild inertia group.                  *)

let MLFW_INERTIA_DATUM = prove
 (`!(k:A ring) p v m d.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_lies_over k (v,m) p /\
        d = v INTER
            fixed_field k
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m))
        ==> d subring_of k /\ d SUBSET v /\ rat_localized_at k p SUBSET d /\
            PID(subring_generated k d) /\ DVR(subring_generated k d) /\
            (!y. y IN ring_carrier k /\
                 (!t. t IN group_carrier
                            (galois_group(subring_generated k d,k) (\x. x))
                      ==> t y = y)
                 ==> ?a b. a IN ring_carrier(subring_generated k d) /\
                           b IN ring_carrier(subring_generated k d) /\
                           ~(b = ring_0(subring_generated k d)) /\
                           ring_mul k b y = a) /\
            group_carrier(galois_group(subring_generated k d,k) (\x. x)) =
            group_carrier
             (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m) /\
            ?P. P subgroup_of galois_group(subring_generated k d,k) (\x. x) /\
                (!t h. t IN group_carrier
                             (galois_group(subring_generated k d,k) (\x. x)) /\
                       h IN P
                       ==> group_mul
                            (galois_group(subring_generated k d,k) (\x. x))
                            (group_mul
                              (galois_group(subring_generated k d,k) (\x. x))
                              t h)
                            (group_inv
                              (galois_group(subring_generated k d,k) (\x. x))
                              t) IN P) /\
                (!h t. h IN group_carrier
                             (galois_group(subring_generated k d,k) (\x. x)) /\
                       t IN group_carrier
                             (galois_group(subring_generated k d,k) (\x. x))
                       ==> group_mul
                            (galois_group(subring_generated k d,k) (\x. x))
                            (group_mul
                              (galois_group(subring_generated k d,k) (\x. x))
                              h t)
                            (group_mul
                              (galois_group(subring_generated k d,k) (\x. x))
                              (group_inv
                                (galois_group(subring_generated k d,k)
                                  (\x. x)) h)
                              (group_inv
                                (galois_group(subring_generated k d,k)
                                  (\x. x)) t)) IN P) /\
                (!h s. h IN P /\ FINITE s /\ s SUBSET ring_carrier k
                       ==> ?a. !y. y IN s
                                   ==> group_pow
                                        (galois_group
                                          (subring_generated k d,k) (\x. x))
                                        h (p EXP a) y = y)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `d:A->bool =
    v INTER
    fixed_field (k:A ring)
     (group_carrier
       (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m))` THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `d = v INTER
        fixed_field k
         (group_carrier
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v) (m:A->bool)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    MLFW_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_RAYNAUD_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d':A->bool`; `mr:A->bool`; `P:(A->A)->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `d':A->bool = d` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:A->bool`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_DVR_DATUM_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d'':A->bool`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `d'':A->bool = d` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:A->bool`))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[];
    EXISTS_TAC `P:(A->A)->bool` THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The module of vectors of a residual representation that is flat at p.     *)
(* For a finite ring b and a homomorphism io from Z/p to b the group b^N     *)
(* with the matrices ring_matrix_map io (r g) is a flat module over the      *)
(* inertia ring of a place over p: level J = {0} of galois_rep_flat_at,      *)
(* FLAT_GALOIS_MODULE_FREE_PUSHFORWARD along the lift of io to (Z/p)/{0},    *)
(* base change from Z_(p) to the inertia ring, and the isomorphism           *)
(* unshift_vector of b^N with the free module.                               *)
(* ------------------------------------------------------------------------- *)

let MLFW_FLAT_VECTORS = prove
 (`!(k:A ring) (r:(A->A)->int^N^N) p v m (b:B ring) io.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring p) r /\
        galois_rep_flat_at (subfield_generated k {},k) I (integer_mod_ring p)
          {ring_0(integer_mod_ring p)} r p /\
        valuation_lies_over k (v,m) p /\
        FINITE(ring_carrier b) /\ ring_homomorphism(integer_mod_ring p,b) io
        ==> flat_galois_module
             (subring_generated k
               (v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m))),k) (\x. x)
             (ring_vector_group b:(B^N)group)
             (\ga u. ring_matrix_vector_mul b (ring_matrix_map io (r ga)) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    MLFW_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `d = v INTER
        fixed_field k
         (group_carrier
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v) (m:A->bool)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `d:A->bool`]
    MLFW_INERTIA_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun n -> ASSUME_TAC(el n (CONJUNCTS th))) [0; 2; 3; 5]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!ga. ga IN group_carrier
              (galois_group
                (subring_generated k (rat_localized_at k p),k) (\x:A. x))
        ==> ring_matrix (integer_mod_ring p) ((r:(A->A)->int^N^N) ga)`
  (LABEL_TAC "rmat") THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `ga:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [galois_rep_flat_at]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `{ring_0(integer_mod_ring p)}`)) THEN
  ASM_REWRITE_TAC[RING_IDEAL_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `b:B ring`; `{ring_0(integer_mod_ring p)}`;
    `io:int->B`] RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_0; IN_SING; FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `fb = ring_quotient_lift (integer_mod_ring p)
           {ring_0(integer_mod_ring p)} (io:int->B)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated k (rat_localized_at k p:A->bool)`; `k:A ring`;
    `\x:A. x`; `dimindex(:N)`;
    `quotient_ring (integer_mod_ring p) {ring_0(integer_mod_ring p)}`;
    `b:B ring`; `fb:(int->bool)->B`;
    `matrix_action
      (quotient_ring (integer_mod_ring p) {ring_0(integer_mod_ring p)})
      (\ga. ring_matrix_map
            (ring_coset (integer_mod_ring p) {ring_0(integer_mod_ring p)})
            ((r:(A->A)->int^N^N) ga))`;
    `matrix_action (b:B ring)
      (\ga. ring_matrix_map (io:int->B) ((r:(A->A)->int^N^N) ga))`]
   FLAT_GALOIS_MODULE_FREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `ga:A->A` THENL
     [DISCH_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `integer_mod_ring p` THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `x:int` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `integer_mod_ring p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:num->int->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (integer_mod_ring p) {ring_0(integer_mod_ring p)}`;
      `b:B ring`; `fb:(int->bool)->B`;
      `\ga:A->A. ring_matrix_map
            (ring_coset (integer_mod_ring p) {ring_0(integer_mod_ring p)})
            ((r:(A->A)->int^N^N) ga)`;
      `ga:A->A`; `u:num->int->bool`] MATRIX_ACTION_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `integer_mod_ring p` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_0];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[matrix_action] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `integer_mod_ring p` THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated k (rat_localized_at k p:A->bool)`;
    `subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`; `\x:A. x`;
    `\x:A. x`; `FST(free_module (b:B ring) {i | i < dimindex(:N)})`;
    `matrix_action (b:B ring)
      (\ga. ring_matrix_map (io:int->B) ((r:(A->A)->int^N^N) ga))`]
   FLAT_GALOIS_MODULE_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 RING_HOMOMORPHISM_INCLUSION;
                 CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_ID];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`;
    `FST(free_module (b:B ring) {i | i < dimindex(:N)})`;
    `matrix_action (b:B ring)
      (\ga. ring_matrix_map (io:int->B) ((r:(A->A)->int^N^N) ga))`;
    `ring_vector_group (b:B ring):(B^N)group`;
    `\(ga:A->A) (u:B^N).
        ring_matrix_vector_mul (b:B ring)
          (ring_matrix_map (io:int->B) ((r:(A->A)->int^N^N) ga)) u`;
    `unshift_vector:B^N->num->B`]
   FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `b:B ring` MODULE_HOMOMORPHISM_UNSHIFT_VECTOR) THEN
      REWRITE_TAC[ring_vector_module; FREE_MODULE; module_homomorphism] THEN
      SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `shift_vector:(num->B)->B^N`) THEN
      REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR]];
    REPEAT STRIP_TAC THENL
     [REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM;
                  RING_VECTOR_MATRIX_VECTOR_MUL];
      REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR]]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts for the weights: matrices over a subfield, powers, and    *)
(* the finite layers {x | x^(p^n) = x} of the residue field at a place of k  *)
(* over p, which cover every finite set (FINITE_FIELD_LAYERS_COVER).         *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_SUBFIELD_GENERATED = prove
 (`!(l:A ring) s (mm:A^N^M) (u:A^N).
        ring_matrix (subfield_generated l s) mm /\
        ring_vector (subfield_generated l s) u
        ==> ring_matrix_vector_mul (subfield_generated l s) mm u =
            ring_matrix_vector_mul l mm u`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC RING_SUM_SUBFIELD_GENERATED THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (l:A ring) s`; `(mm:A^N^M)$i$j`;
                 `(u:A^N)$j`] RING_MUL) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]);;

let MLFW_POW_SUB1 = prove
 (`!(r:A ring) x q.
        x IN ring_carrier r /\ ~(q = 0) /\ ring_pow r x (q - 1) = ring_1 r
        ==> ring_pow r x q = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = SUC(q - 1)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(q = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_pow; RING_MUL_RID]);;

let MLFW_RING_MUL_LCOMM = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r a (ring_mul r b c) = ring_mul r b (ring_mul r a c)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

let MLFW_RESIDUE_LAYERS = prove
 (`!(k:A ring) p v m f (s:(A->bool)->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_lies_over k (v,m) p /\ FINITE s /\
        s SUBSET ring_carrier(quotient_ring (subring_generated k v) m)
        ==> ?n. ~(n = 0) /\
                (!x. x IN s
                     ==> ring_pow (quotient_ring (subring_generated k v) m)
                           x (p EXP (f * n)) = x) /\
                (!x. x IN ring_carrier
                           (quotient_ring (subring_generated k v) m) /\
                     ring_pow (quotient_ring (subring_generated k v) m)
                       x (p EXP f) = x
                     ==> ring_pow (quotient_ring (subring_generated k v) m)
                           x (p EXP (f * n)) = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    MLFW_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `RK = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  SUBGOAL_THEN `algebraically_closed_field(RK:(A->bool)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "RK" THEN
    MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `normal_extension(subfield_generated RK {},RK) (I:(A->bool)->(A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "RK" THEN
    MATCH_MP_TAC ALGEBRAIC_VALUATION_SUBRING_RESIDUE_ALGEBRAIC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(RK:(A->bool)ring)) /\ ~(ring_char RK = 0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(A->bool)->(A->bool)`; `subfield_generated (RK:(A->bool)ring) {}`;
    `RK:(A->bool)ring`; `s:(A->bool)->bool`] FINITE_FIELD_LAYERS_COVER) THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_EQ_SUBRING; FINITE_PRIME_SUBRING;
               CARD_PRIME_SUBRING; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `x:A->bool` THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`RK:(A->bool)ring`; `p:num`; `n:num`; `x:A->bool`]
      FINITE_FIELD_LAYER_POW) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `f:num` o CONJUNCT1) THEN REWRITE_TAC[];
    MP_TAC(ISPECL [`RK:(A->bool)ring`; `p:num`; `f:num`; `x:A->bool`]
      FINITE_FIELD_LAYER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
    REWRITE_TAC[MULT_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* A character ps of the inertia group with values in a finite field Fq      *)
(* (p^f elements) whose line Fq(ps) is flat over the inertia ring: for every *)
(* io: Fq -> residue field, io o ps is the tame character of level f to a    *)
(* power with digits <= 1 (FVECT_HOPF_ORDER_TAME_CHARACTER for M = Fq).      *)
(* ------------------------------------------------------------------------- *)

let FVECT_HOPF_ORDER_TAME_CHARACTER_FIELD = prove
 (`!(k:A ring) p v m (Fq:K ring) (ps:(A->A)->K) io z f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        field Fq /\ FINITE(ring_carrier Fq) /\ ring_char Fq = p /\
        CARD(ring_carrier Fq) = p EXP f /\
        (!t. t IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> ps t IN ring_carrier Fq) /\
        flat_galois_module
         (subring_generated k
           (v INTER
            fixed_field k
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m))),k) (\x. x)
         (ring_additive_group Fq) (\t x. ring_mul Fq (ps t) x) /\
        ring_homomorphism(Fq,quotient_ring (subring_generated k v) m) io /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP f - 1) = ring_of_num k p
        ==> ?a. (!i. a i <= 1) /\
                !t. t IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)
                    ==> io (ps t) =
                        ring_pow (quotient_ring (subring_generated k v) m)
                          (tame_character (k,v,m) z t)
                          (nsum {i | i < f} (\i. a i * p EXP i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
    `ring_additive_group (Fq:K ring)`;
    `\(t:A->A) (x:K). ring_mul Fq ((ps:(A->A)->K) t) x`;
    `Fq:K ring`; `ring_mul (Fq:K ring)`; `ring_1 (Fq:K ring)`;
    `io:K->A->bool`; `z:A`; `f:num`] FVECT_HOPF_ORDER_TAME_CHARACTER) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL; RING_1; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB;
                 RING_MUL_LID; FIELD_NONTRIVIAL; GSYM RING_MUL_ASSOC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN EXISTS_TAC `x:K` THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MLFW_RING_MUL_LCOMM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dig")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  USE_THEN "dig" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The line of a common eigenvector is flat. Let l be a field of             *)
(* characteristic p with finite subfields F0 SUBSET F1, w a nonzero vector   *)
(* with coordinates in F1 and ps a character of the inertia group with       *)
(* values in F0 such that r(sg) w = ps(sg) w over l. Then the additive group *)
(* of F0 with the action of ps is flat over the inertia ring: it embeds by   *)
(* c |-> c w into the flat module F1^N (MLFW_FLAT_VECTORS).                  *)
(* ------------------------------------------------------------------------- *)

let MLFW_FLAT_EIGENLINE = prove
 (`!(k:A ring) (r:(A->A)->int^N^N) p v m (l:B ring) F0 F1
    (ps:(A->A)->B) (w:B^N).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring p) r /\
        galois_rep_flat_at (subfield_generated k {},k) I (integer_mod_ring p)
          {ring_0(integer_mod_ring p)} r p /\
        valuation_lies_over k (v,m) p /\
        field l /\ ring_char l = p /\
        F0 subfield_of l /\ F1 subfield_of l /\ FINITE F1 /\ F0 SUBSET F1 /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> w$i IN F1) /\
        ~(w = lambda i. ring_0 l) /\
        (!sg. sg IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m)
              ==> ps sg IN F0 /\
                  ring_matrix_vector_mul l
                    (ring_matrix_map (ring_of_int l) (r sg)) w =
                  (lambda i. ring_mul l (ps sg) (w$i)))
        ==> flat_galois_module
             (subring_generated k
               (v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m))),k) (\x. x)
             (ring_additive_group(subfield_generated l F0))
             (\t x. ring_mul (subfield_generated l F0) (ps t) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "eig" (last(CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l F0) = (F0:B->bool) /\
    ring_carrier(subfield_generated l F1) = (F1:B->bool) /\
    F0 SUBSET ring_carrier l /\ F1 SUBSET ring_carrier (l:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:B. x IN F1 /\ y IN F1 ==> ring_mul l x y IN F1) /\
    (!x y:B. x IN F0 /\ y IN F0 ==> ring_mul l x y IN F0) /\
    (!n. ring_of_int l n IN (F1:B->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (l:B ring) F1`; `x:B`; `y:B`]
        RING_MUL);
      MP_TAC(ISPECL [`subfield_generated (l:B ring) F0`; `x:B`; `y:B`]
        RING_MUL);
      MP_TAC(ISPECL [`subfield_generated (l:B ring) F1`; `n:int`]
        RING_OF_INT)] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED;
                    RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN F0 ==> x IN ring_carrier l) /\
    (!x:B. x IN F1 ==> x IN ring_carrier l) /\
    (!x:B. x IN F0 ==> x IN F1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N) ==> (w:B^N)$i IN ring_carrier l`
  (LABEL_TAC "wcar") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?i0. 1 <= i0 /\ i0 <= dimindex(:N) /\ ~((w:B^N)$i0 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(w:B^N = lambda i. ring_0 l)` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring p,subfield_generated l F1)
      (ring_of_int (l:B ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (l:B ring) F1`; `p:num`]
      RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED;
                    RING_CHAR_SUBFIELD_GENERATED; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `r:(A->A)->int^N^N`; `p:num`; `v:A->bool`; `m:A->bool`;
    `subfield_generated (l:B ring) F1`; `ring_of_int (l:B ring)`]
   MLFW_FLAT_VECTORS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d = v INTER
        fixed_field k
         (group_carrier
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v) (m:A->bool)))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `d:A->bool`]
    MLFW_INERTIA_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun n -> ASSUME_TAC(el n (CONJUNCTS th))) [3; 5; 6]) THEN
  MP_TAC(ISPECL
   [`subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`;
    `ring_vector_group (subfield_generated (l:B ring) F1):(B^N)group`;
    `\(ga:A->A) (u:B^N).
        ring_matrix_vector_mul (subfield_generated (l:B ring) F1)
          (ring_matrix_map (ring_of_int l) ((r:(A->A)->int^N^N) ga)) u`;
    `ring_additive_group (subfield_generated (l:B ring) F0)`;
    `\(t:A->A) (x:B).
        ring_mul (subfield_generated l F0) ((ps:(A->A)->B) t) x`;
    `\c:B. (lambda i. ring_mul l c ((w:B^N)$i)):B^N`]
   FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
              RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              CONJUNCT2 SUBFIELD_GENERATED; ring_vector] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_ADD_RDISTRIB];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `(w:B^N)$i0`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i0:num` o GEN_REWRITE_RULE I [CART_EQ]) THEN
    ASM_SIMP_TAC[LAMBDA_BETA];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`ga:A->A`; `x:B`] THEN STRIP_TAC THEN
  USE_THEN "eig" (MP_TAC o SPEC `ga:A->A`) THEN
  MLFW_ASM_REWRITE_TAC "eig" [] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `F1:B->bool`;
    `ring_matrix_map (ring_of_int (l:B ring)) ((r:(A->A)->int^N^N) ga)`;
    `(lambda i. ring_mul l x ((w:B^N)$i)):B^N`]
   RING_MATRIX_VECTOR_MUL_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ring_matrix; ring_vector; RING_MATRIX_MAP_COMPONENT;
                 LAMBDA_BETA];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `ring_matrix_map (ring_of_int (l:B ring)) ((r:(A->A)->int^N^N) ga)`;
    `x:B`; `w:B^N`] RING_MATRIX_VECTOR_MUL_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ring_matrix; ring_vector; RING_MATRIX_MAP_COMPONENT;
                 RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
  MATCH_MP_TAC MLFW_RING_MUL_LCOMM THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* W2: the tame weights of a residual representation that is flat at p. A    *)
(* common eigenvector w of the inertia group over the residue field with a   *)
(* character psi of order dividing p^f - 1 has psi = (tame character of      *)
(* level f)^j with j = sum a_i p^i, a_i <= 1. Proof: the coordinates of w    *)
(* lie in a finite layer F1 of the residue field containing F0 = {x |        *)
(* x^(p^f) = x} (MLFW_RESIDUE_LAYERS), the line F0 w is flat                 *)
(* (MLFW_FLAT_EIGENLINE), and FVECT_HOPF_ORDER_TAME_CHARACTER_FIELD applies  *)
(* to F0 with the inclusion into the residue field.                          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_FLAT_INERTIA_TAME_WEIGHTS = prove
 (`!(k:A ring) (r:(A->A)->int^N^N) p v m f z (psi:(A->A)->(A->bool))
    (w:(A->bool)^N).
   algebraically_closed_field k /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\ prime p /\ ~(p =
     2) /\ residual_galois_rep (subfield_generated k {},k) I
     (integer_mod_ring p) r /\
   galois_rep_flat_at (subfield_generated k {},k) I (integer_mod_ring p)
     {ring_0(integer_mod_ring p)} r p /\ valuation_lies_over k (v,m) p
     /\ 1 <= f /\
   z IN ring_carrier k /\ ring_pow k z (p EXP f - 1) = ring_of_num k p /\
   ring_vector (quotient_ring (subring_generated k v) m) w /\ ~(w =
     (lambda i. ring_0 (quotient_ring (subring_generated k v) m))) /\
   (!sg. sg IN group_carrier(inertia_group(subfield_generated k {},k) I
     (subring_generated k v) m)
         ==> psi sg IN ring_carrier(quotient_ring (subring_generated k v) m) /\
             ring_pow (quotient_ring (subring_generated k v)
               m) (psi sg) (p EXP f - 1) = ring_1
               (quotient_ring (subring_generated k v) m) /\
             ring_matrix_vector_mul (quotient_ring (subring_generated k v) m)
               (ring_matrix_map (ring_of_int (quotient_ring
                 (subring_generated k v) m)) (r sg)) w =
             (lambda i. ring_mul (quotient_ring
               (subring_generated k v) m) (psi sg) (w$i)))
   ==> ?a. (!i. a i <= 1) /\
           !sg. sg IN
             group_carrier(inertia_group(subfield_generated k
             {},k) I (subring_generated k v) m)
                ==> psi sg = ring_pow (quotient_ring
                  (subring_generated k v) m)
                  (tame_character (k,v,m) z sg)
                                (nsum {i | i < f} (\i. a i * p EXP i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "eig" (last(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    MLFW_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `RK = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  SUBGOAL_THEN `algebraically_closed_field(RK:(A->bool)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "RK" THEN
    MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(f = 0) /\ ~(p = 0) /\ ~(p EXP f = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN UNDISCH_TAC `1 <= f` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (w:(A->bool)^N)$i IN ring_carrier RK`
  (LABEL_TAC "wcar") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_vector]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `f:num`;
    `{(w:(A->bool)^N)$i | i IN 1..dimindex(:N)}`] MLFW_RESIDUE_LAYERS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_NUMSEG] THEN
      USE_THEN "wcar" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IN_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wlay") (LABEL_TAC "lay")))) THEN
  MP_TAC(ISPECL [`RK:(A->bool)ring`; `f * n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_FINITE_SUBFIELD) THEN
  MP_TAC(ISPECL [`RK:(A->bool)ring`; `f:num`]
    ALGEBRAICALLY_CLOSED_FIELD_FINITE_SUBFIELD) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; HAS_SIZE] THEN
  ABBREV_TAC
   `F0 = {x:A->bool | x IN ring_carrier RK /\
                      ring_pow RK x (p EXP f) = x}` THEN
  ABBREV_TAC
   `F1 = {x:A->bool | x IN ring_carrier RK /\
                      ring_pow RK x (p EXP (f * n)) = x}` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(F0:(A->bool)->bool) SUBSET F1 /\
    (!i. 1 <= i /\ i <= dimindex(:N) ==> (w:(A->bool)^N)$i IN F1) /\
    (!sg. sg IN group_carrier
                 (inertia_group(subfield_generated k {},k) I
                    (subring_generated k v) m)
          ==> (psi:(A->A)->A->bool) sg IN F0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["F0"; "F1"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "lay" (fun th -> MESON_TAC[th]);
      REPEAT STRIP_TAC THENL
       [USE_THEN "wcar" MATCH_MP_TAC; USE_THEN "wlay" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
      USE_THEN "eig" (MP_TAC o SPEC `sg:A->A`) THEN
      MLFW_ASM_REWRITE_TAC "eig" [] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLFW_POW_SUB1 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `r:(A->A)->int^N^N`; `p:num`; `v:A->bool`; `m:A->bool`;
    `RK:(A->bool)ring`; `F0:(A->bool)->bool`; `F1:(A->bool)->bool`;
    `psi:(A->A)->A->bool`; `w:(A->bool)^N`] MLFW_FLAT_EIGENLINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `sg:A->A`) THEN
    MLFW_ASM_REWRITE_TAC "eig" [] THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
    `subfield_generated (RK:(A->bool)ring) F0`; `psi:(A->A)->A->bool`;
    `\x:A->bool. x`; `z:A`; `f:num`]
   FVECT_HOPF_ORDER_TAME_CHARACTER_FIELD) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_CHAR_SUBFIELD_GENERATED;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM I_DEF; RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* W1: if the inertia group at a place over p has no stable line in F_p^2    *)
(* (r flat at p, p odd), then over the residue field it has eigenvectors     *)
(* with the fundamental characters of level 2: the tame character th of z,   *)
(* z^(p^2 - 1) = p, and th^p. A common eigenvector w has psi = th^(a0 + a1   *)
(* p) with a0, a1 <= 1 (W2 at f = 2); (0,0) and (1,1) give characters with   *)
(* values in F_p (1 and the cyclotomic character, by                         *)
(* TAME_CHARACTER_POW_CYCLOTOMIC), which is excluded; the other eigenvector  *)
(* is the Frobenius image of w.                                              *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_flatweights_saved_interface;;
type_invention_error := ml_p_flatweights_saved_tie;;
