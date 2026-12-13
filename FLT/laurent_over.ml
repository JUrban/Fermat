(* ========================================================================= *)
(* Laurent series over a subfield.                                           *)
(*                                                                           *)
(* For a field k and a set s of elements of k, laurent_over k s is the set   *)
(* of the Laurent series over k (the elements of laurent_field k) all of     *)
(* whose coefficients lie in s. For a subfield s of k:                       *)
(*                                                                           *)
(*   LAURENT_OVER_SUBFIELD  laurent_over k s is a subfield of laurent_field  *)
(*       k: it is the image of the Laurent series over s (the field          *)
(*       subring_generated k s) under the coefficient map of the inclusion   *)
(*       (LAURENT_OVER_COEFFMAP_IMAGE);                                      *)
(*   LAURENT_COEFFMAP_OVER, LAURENT_COEFFMAP_OVER_HOMOMORPHISM  a ring       *)
(*       homomorphism h from s to a field k' acts on the coefficients of     *)
(*       the series over s, and this is a ring homomorphism from             *)
(*       laurent_over k s to laurent_field k';                               *)
(*   LAURENT_RELATIONS_OVER_SUBFIELD  for finitely many series x i over s,   *)
(*       every linear relation sum c i * x i = 0 with coefficients c i in k  *)
(*       is a combination, with coefficients in k, of relations with         *)
(*       coefficients in s;                                                  *)
(*   LAURENT_INDEPENDENT_OVER_SUBFIELD  finitely many series over s that     *)
(*       are linearly independent over s are linearly independent over k.    *)
(*                                                                           *)
(* The last two are linear algebra over a subfield, proved first for vectors *)
(* given by coordinates: the relations over an extension field of vectors    *)
(* with coordinates in a subfield are spanned by the relations over the      *)
(* subfield (FIELD_RELATIONS_OVER_SUBFIELD), so that vectors with            *)
(* coordinates in the subfield that are independent over it are independent  *)
(* over the extension field (FIELD_INDEPENDENT_OVER_SUBFIELD). The proof is  *)
(* an induction on the number of vectors: a zero vector contributes the      *)
(* relation that picks it out, and a vector v a with a nonzero coordinate    *)
(* v a d0 is eliminated: the relations among the vectors                     *)
(* v i - (v i d0 / v a d0) v a for the other indices i are the relations of  *)
(* the whole family, the coefficient at a being determined by the others.    *)
(* A relation of Laurent series is a relation of their coefficient vectors   *)
(* (LAURENT_CONST_COMBINATION_EQ_0).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 18 theorems of this file are kept.  *)

let laurent_over_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_laurent.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := true;;

let laurent_over_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A map through which a homomorphism factors over an epimorphism is a       *)
(* homomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_THROUGH_EPIMORPHISM = prove
 (`!r1 r2 r3 (f:A->B) (f':A->C) (h:B->C).
        ring_epimorphism(r1,r2) f /\ ring_homomorphism(r1,r3) f' /\
        (!x. x IN ring_carrier r1 ==> h(f x) = f' x)
        ==> ring_homomorphism(r2,r3) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "im"))
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC I [ring_homomorphism] THEN
  USE_THEN "im" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
                RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_ADD;
                RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER;
                RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The Laurent series with all coefficients in a set.                        *)
(* ------------------------------------------------------------------------- *)

let laurent_over = new_definition
 `laurent_over (k:A ring) (s:A->bool) =
    {x | x IN ring_carrier(laurent_field k) /\
         !i. laurent_coeff k i x IN s}`;;

let IN_LAURENT_OVER = prove
 (`!(k:A ring) s x.
        x IN laurent_over k s <=>
        x IN ring_carrier(laurent_field k) /\
        !i. laurent_coeff k i x IN s`,
  REWRITE_TAC[laurent_over; IN_ELIM_THM]);;

let LAURENT_OVER_SUBSET_CARRIER = prove
 (`!(k:A ring) s. laurent_over k s SUBSET ring_carrier(laurent_field k)`,
  SIMP_TAC[SUBSET; IN_LAURENT_OVER]);;

let LAURENT_OVER_MONO = prove
 (`!(k:A ring) s s'.
        s SUBSET s' ==> laurent_over k s SUBSET laurent_over k s'`,
  REWRITE_TAC[SUBSET; IN_LAURENT_OVER] THEN MESON_TAC[]);;

let LAURENT_CONST_IN_LAURENT_OVER = prove
 (`!(k:A ring) s c.
        field k /\ s subring_of k /\ c IN s
        ==> laurent_const k c IN laurent_over k s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_LAURENT_OVER; LAURENT_CONST] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0]);;

let LAURENT_EMBED_IN_LAURENT_OVER = prove
 (`!(k:A ring) s p.
        field k /\ s subring_of k /\
        p IN ring_carrier(powser_ring k (:1)) /\ (!d. coeff d p IN s)
        ==> laurent_embed k p IN laurent_over k s`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_LAURENT_OVER; LRF_EMBED; LAURENT_COEFF_EMBED] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0]);;

(* ------------------------------------------------------------------------- *)
(* Over a subfield s the set is the image of the Laurent series over s       *)
(* under the coefficient map of the inclusion, hence a subfield.             *)
(* ------------------------------------------------------------------------- *)

let LAURENT_OVER_COEFFMAP_IMAGE = prove
 (`!(k:A ring) s.
        field k /\ s subfield_of k
        ==> laurent_over k s =
            IMAGE (laurent_coeffmap (subring_generated k s,k) (\x. x))
                  (ring_carrier(laurent_field(subring_generated k s)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subfield_of]) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k (s:A->bool)) = s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field(subring_generated k (s:A->bool)))
        ==> laurent_coeffmap (subring_generated k s,k) (\x. x) z IN
            ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i
                  (laurent_coeffmap (subring_generated k s,k) (\x. x) z) =
                laurent_coeff (subring_generated k s) i z`
  (LABEL_TAC "F") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (s:A->bool)`; `k:A ring`;
                   `\x:A. x`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_LAURENT_OVER] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    MP_TAC(ISPECL
     [`subring_generated k (s:A->bool)`;
      `\i. laurent_coeff k i (x:((1->num)->A)#((1->num)->A)->bool)`;
      `b:int`] LAURENT_OF) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN STRIP_TAC THEN
    EXISTS_TAC
     `laurent_of (subring_generated k s)
        (\i. laurent_coeff k i (x:((1->num)->A)#((1->num)->A)->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->A)#((1->num)->A)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[LAURENT_COEFF_IN_CARRIER]]);;

let LAURENT_OVER_SUBFIELD = prove
 (`!(k:A ring) s.
     field k /\ s subfield_of k
     ==> laurent_over k s subfield_of laurent_field k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subfield_of]) THEN
  ASM_SIMP_TAC[LAURENT_OVER_COEFFMAP_IMAGE] THEN
  MATCH_MP_TAC(MESON[RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE]
   `!(j:B->C) l m.
        field l /\ field m /\ ring_homomorphism(l,m) j
        ==> IMAGE j (ring_carrier l) subfield_of m`) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; RING_HOMOMORPHISM_LAURENT_COEFFMAP;
               RING_HOMOMORPHISM_INCLUSION]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism on the subfield acts on the coefficients.                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_OVER = prove
 (`!(k:A ring) (k':B ring) s h x.
        field k /\ field k' /\ s subfield_of k /\
        ring_homomorphism(subring_generated k s,k') h /\
        x IN laurent_over k s
        ==> laurent_coeffmap (k,k') h x IN ring_carrier(laurent_field k') /\
            !i. laurent_coeff k' i (laurent_coeffmap (k,k') h x) =
                h(laurent_coeff k i x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LAURENT_OVER; subfield_of] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  REWRITE_TAC[laurent_coeffmap] THEN
  MP_TAC(ISPECL [`k':B ring`;
     `\i. (h:A->B)(laurent_coeff k i
                     (x:((1->num)->A)#((1->num)->A)->bool))`;
     `b:int`] LAURENT_OF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE]);;

let LAURENT_COEFFMAP_OVER_HOMOMORPHISM = prove
 (`!(k:A ring) (k':B ring) s h.
     field k /\ field k' /\ s subfield_of k /\
     ring_homomorphism(subring_generated k s,k') h
     ==> ring_homomorphism
          (subring_generated (laurent_field k) (laurent_over k s),
           laurent_field k')
          (laurent_coeffmap (k,k') h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subfield_of]) THEN
  MATCH_MP_TAC(ISPECL
   [`laurent_field(subring_generated k (s:A->bool))`;
    `subring_generated (laurent_field k) (laurent_over k (s:A->bool))`;
    `laurent_field(k':B ring)`;
    `laurent_coeffmap (subring_generated k s,k) (\x:A. x)`;
    `laurent_coeffmap (subring_generated k s,k':B ring) (h:A->B)`;
    `laurent_coeffmap (k:A ring,k':B ring) (h:A->B)`]
   RING_HOMOMORPHISM_THROUGH_EPIMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_epimorphism] THEN
    SUBGOAL_THEN `laurent_over k (s:A->bool) subring_of laurent_field k`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_OVER_SUBFIELD; SUBFIELD_IMP_SUBRING_OF];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] LAURENT_OVER_COEFFMAP_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "im") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
        ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
        USE_THEN "im" (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
        REWRITE_TAC[SUBSET_REFL]];
      USE_THEN "im" (ACCEPT_TAC o SYM)];
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (s:A->bool)`; `k:A ring`;
                   `\x:A. x`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [laurent_coeffmap] THEN
    GEN_REWRITE_TAC RAND_CONV [laurent_coeffmap] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a finite combination of Laurent series with constant  *)
(* coefficients; such a combination is zero exactly when its coefficient     *)
(* vectors satisfy the same relation.                                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_CONST_COMBINATION = prove
 (`!(k:A ring) (c:B->A) x i t.
        field k /\ FINITE t /\
        (!a. a IN t ==> c a IN ring_carrier k /\
                        x a IN ring_carrier(laurent_field k))
        ==> laurent_coeff k i
              (ring_sum (laurent_field k) t
                 (\a. ring_mul (laurent_field k) (laurent_const k (c a))
                                (x a))) =
            ring_sum k t (\a. ring_mul k (c a) (laurent_coeff k i (x a)))`,
  let lemma = prove
   (`!(k:A ring) c z i.
        field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i
              (ring_mul (laurent_field k) (laurent_const k c) z) =
            ring_mul k c (laurent_coeff k i z)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_REP) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `m:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN `poly_const k (c:A) IN ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (laurent_const k c)
        (ring_div (laurent_field k) (laurent_embed k p)
           (ring_pow (laurent_field k) (laurent_t k) m)) =
      ring_div (laurent_field k)
        (laurent_embed k (poly_mul k (poly_const k (c:A)) p))
        (ring_pow (laurent_field k) (laurent_t k) m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[laurent_const] THEN ASM_SIMP_TAC[LRF_EMBED] THEN
      MATCH_MP_TAC LRF_MUL_DIV THEN
      ASM_SIMP_TAC[LRF_EMBED; LRF_T_POW; LAURENT_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_REP; LRF_POWSER_CLOSED] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    MATCH_MP_TAC COEFF_POLY_LMUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; RING_POWERSERIES_COEFF]) in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; LRF_COEFF_0] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM; RING_MUL; LAURENT_CONST; LAURENT_COEFF_IN_CARRIER;
               LAURENT_COEFF_ADD; lemma]);;

let LAURENT_CONST_COMBINATION_EQ_0 = prove
 (`!(k:A ring) (c:B->A) x t.
        field k /\ FINITE t /\
        (!a. a IN t ==> c a IN ring_carrier k /\
                        x a IN ring_carrier(laurent_field k))
        ==> (ring_sum (laurent_field k) t
               (\a. ring_mul (laurent_field k) (laurent_const k (c a))
                              (x a)) =
             ring_0(laurent_field k) <=>
             !i. ring_sum k t
                   (\a. ring_mul k (c a) (laurent_coeff k i (x a))) =
                 ring_0 k)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> X_GEN_TAC `i:int` THEN
      MP_TAC(AP_TERM `laurent_coeff (k:A ring) i` th)) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_CONST_COMBINATION; LRF_COEFF_0];
    DISCH_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_SUM; RING_0; LAURENT_COEFF_CONST_COMBINATION;
                 LRF_COEFF_0]]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra over a subfield, for vectors given by coordinates: the     *)
(* relations over the field of vectors with coordinates in a subfield are    *)
(* spanned by the relations over the subfield.                               *)
(* ------------------------------------------------------------------------- *)

let FIELD_RELATIONS_OVER_SUBFIELD = prove
 (`!(k:A ring) s (t:B->bool) (v:B->C->A) c.
        field k /\ s subfield_of k /\ FINITE t /\
        (!i d. i IN t ==> v i d IN s) /\
        (!i. i IN t ==> c i IN ring_carrier k) /\
        (!d. ring_sum k t (\i. ring_mul k (c i) (v i d)) = ring_0 k)
        ==> ?n (e:num->A) (m:num->B->A).
              (!j. j < n ==> e j IN ring_carrier k) /\
              (!j i. j < n /\ i IN t ==> m j i IN s) /\
              (!j d. j < n
                     ==> ring_sum k t (\i. ring_mul k (m j i) (v i d)) =
                         ring_0 k) /\
              (!i. i IN t
                   ==> c i = ring_sum k {j | j < n}
                               (\j. ring_mul k (e j) (m j i)))`,
  let sumsub = prove
   (`!(r:A ring) (t:B->bool) c f u p.
        FINITE t /\ p IN ring_carrier r /\
        (!i. i IN t ==> c i IN ring_carrier r /\ f i IN ring_carrier r /\
                        u i IN ring_carrier r)
        ==> ring_sum r t
              (\i. ring_mul r (c i)
                     (ring_sub r (f i) (ring_mul r (u i) p))) =
            ring_sub r (ring_sum r t (\i. ring_mul r (c i) (f i)))
                       (ring_mul r
                          (ring_sum r t (\i. ring_mul r (c i) (u i))) p)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r t
        (\i:B. ring_sub r (ring_mul r (c i) (f i))
                          (ring_mul r (ring_mul r (c i) (u i)) (p:A)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:B`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL_ASSOC; RING_MUL];
      MP_TAC(ISPECL
       [`r:A ring`; `\i:B. ring_mul r (c i) (f i):A`;
        `\i:B. ring_mul r (ring_mul r (c i) (u i)) (p:A)`; `t:B->bool`]
       RING_SUM_SUB) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_RMUL THEN
      ASM_SIMP_TAC[RING_MUL]])
  and sumpair = prove
   (`!(r:A ring) (t:B->bool) n (e:num->A) m c b.
        FINITE t /\
        (!j. j < n ==> e j IN ring_carrier r) /\
        (!j i. j < n /\ i IN t ==> m j i IN ring_carrier r) /\
        (!i. i IN t ==> b i IN ring_carrier r) /\
        (!i. i IN t
             ==> c i = ring_sum r {j | j < n}
                         (\j. ring_mul r (e j) (m j i)))
        ==> ring_sum r t (\i. ring_mul r (c i) (b i)) =
            ring_sum r {j | j < n}
              (\j. ring_mul r (e j)
                     (ring_sum r t (\i. ring_mul r (m j i) (b i))))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r t
        (\i:B. ring_sum r {j | j < n}
                 (\j. ring_mul r ((e:num->A) j)
                        (ring_mul r (m j i) (b i))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL])
  and sumins = prove
   (`!(r:A ring) (t:B->bool) a p q f.
        FINITE t /\ ~(a IN t) /\ p IN ring_carrier r /\
        f a IN ring_carrier r
        ==> ring_sum r (a INSERT t)
              (\i. ring_mul r (if i = a then p else q i) (f i)) =
            ring_add r (ring_mul r p (f a))
                       (ring_sum r t (\i. ring_mul r (q i) (f i)))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[])
  and sumapp = prove
   (`!(r:A ring) n p q (f:num->A) u.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_sum r {j | j < SUC n}
              (\j. ring_mul r (if j = n then p else f j)
                              (if j = n then q else u j)) =
            ring_add r
              (ring_sum r {j | j < n} (\j. ring_mul r (f j) (u j)))
              (ring_mul r p q)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG_LT; RING_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(j:num = n)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[LT_REFL])
  and rr1 = RING_RULE
   `!r ca z al ai p q:A.
        ca IN ring_carrier r /\ z IN ring_carrier r /\
        al IN ring_carrier r /\ ai IN ring_carrier r /\
        p IN ring_carrier r /\ q IN ring_carrier r /\
        ring_add r (ring_mul r ca z) p = ring_0 r /\
        ring_add r (ring_mul r ca al) q = ring_0 r /\
        ring_mul r al ai = ring_1 r
        ==> ring_sub r p (ring_mul r q (ring_mul r ai z)) = ring_0 r`
  and rr2 = RING_RULE
   `!r s1 ai z p:A.
        s1 IN ring_carrier r /\ ai IN ring_carrier r /\
        z IN ring_carrier r /\ p IN ring_carrier r /\
        ring_sub r p (ring_mul r s1 (ring_mul r ai z)) = ring_0 r
        ==> ring_add r
              (ring_mul r (ring_sub r (ring_0 r) (ring_mul r s1 ai)) z) p =
            ring_0 r`
  and rr3 = RING_RULE
   `!r ca al ai q:A.
        ca IN ring_carrier r /\ al IN ring_carrier r /\
        ai IN ring_carrier r /\ q IN ring_carrier r /\
        ring_add r (ring_mul r ca al) q = ring_0 r /\
        ring_mul r al ai = ring_1 r
        ==> ca = ring_sub r (ring_0 r) (ring_mul r q ai)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  MAP_EVERY (fun x -> SPEC_TAC(x,x)) [`c:B->A`; `v:B->C->A`] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`t:B->bool`,`t:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `(\j. ring_0 k):num->A`; `(\j i. ring_0 k):num->B->A`] THEN
    REWRITE_TAC[LT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `t:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`v:B->C->A`; `c:B->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel0"))) THEN
  SUBGOAL_THEN
   `(!d. (v:B->C->A) a d IN s) /\ (!i d. i IN t ==> v i d IN s) /\
    (c:B->A) a IN ring_carrier k /\ (!i. i IN t ==> c i IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!d. (v:B->C->A) a d IN ring_carrier k) /\
    (!i d. i IN t ==> v i d IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ring_add k (ring_mul k (c a) ((v:B->C->A) a d))
                   (ring_sum k t (\i. ring_mul k (c i) (v i d))) = ring_0 k`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `d:C` THEN REMOVE_THEN "rel0" (MP_TAC o SPEC `d:C`) THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `!d. (v:B->C->A) a d = ring_0 k` THENL
   [SUBGOAL_THEN
     `!d. ring_sum k t (\i. ring_mul k (c i) ((v:B->C->A) i d)) = ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `d:C` THEN REMOVE_THEN "rel" (MP_TAC o SPEC `d:C`) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_SUM];
      ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPECL [`v:B->C->A`; `c:B->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:num->A`
     (X_CHOOSE_THEN `m:num->B->A` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`SUC n`;
      `\j. if j = n then (c:B->A) a else (e:num->A) j`;
      `\j i. if j = n then (if i = a then ring_1 k else ring_0 k)
             else (if i = a then ring_0 k else (m:num->B->A) j i)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[LT] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num`; `i:B`] THEN
      REWRITE_TAC[LT; IN_INSERT] THEN
      REPEAT(COND_CASES_TAC THEN
             ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]);
      MAP_EVERY X_GEN_TAC [`j:num`; `d:C`] THEN DISCH_TAC THEN
      ASM_CASES_TAC `j:num = n` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `t:B->bool`; `a:B`; `ring_1 k:A`;
          `(\i. ring_0 k):B->A`; `\i. (v:B->C->A) i d`] sumins) THEN
        ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN
         `ring_sum k t (\i. ring_mul k (ring_0 k) ((v:B->C->A) i d)) =
          ring_0 k`
        SUBST1_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_LZERO];
          SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0; RING_1]];
        SUBGOAL_THEN `j < n` ASSUME_TAC THENL
         [ASM_SMT_TAC[LT]; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `t:B->bool`; `a:B`; `ring_0 k:A`;
          `(m:num->B->A) j`; `\i. (v:B->C->A) i d`] sumins) THEN
        ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0]];
      X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `n:num`; `(c:B->A) a`;
        `if (i:B) = a then ring_1 k else ring_0 (k:A ring)`; `e:num->A`;
        `\j. if i = a then ring_0 k else (m:num->B->A) j i`] sumapp) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        REWRITE_TAC[RING_0; RING_1];
        REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [IN_INSERT]) THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_sum k {j | j < n}
            (\j. ring_mul k ((e:num->A) j) (ring_0 k)) = ring_0 k`
        SUBST1_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
          ASM_SIMP_TAC[RING_MUL_RID; RING_ADD_LZERO]];
        SUBGOAL_THEN `~(i:B = a)` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_SUM]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d0:C` o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `(v:B->C->A) a d0`]
    IN_SUBFIELD_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ai = ring_inv k ((v:B->C->A) a d0)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ai:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPECL
   [`\i d. ring_sub k ((v:B->C->A) i d)
             (ring_mul k (v i d0) (ring_mul k ai (v a d)))`;
    `c:B->A`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `d:C` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `t:B->bool`; `c:B->A`; `\i. (v:B->C->A) i d`;
        `\i. (v:B->C->A) i d0`; `ring_mul k ai ((v:B->C->A) a d)`]
       sumsub) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[]] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC rr1 THEN
      MAP_EVERY EXISTS_TAC [`(c:B->A) a`; `(v:B->C->A) a d0`] THEN
      ASM_SIMP_TAC[RING_SUM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:num->A`
   (X_CHOOSE_THEN `m:num->B->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!j i. j < n /\ i IN t ==> (m:num->B->A) j i IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ring_sum k t
              (\i. ring_mul k ((m:num->B->A) j i) ((v:B->C->A) i d0)) IN s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `e:num->A`;
    `\j i. if i = a
           then ring_sub k (ring_0 k)
                  (ring_mul k
                     (ring_sum k t
                        (\i. ring_mul k ((m:num->B->A) j i)
                                        ((v:B->C->A) i d0)))
                     ai)
           else m j i`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`j:num`; `i:B`] THEN REWRITE_TAC[IN_INSERT] THEN
    STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_0] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `d:C`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `t:B->bool`; `a:B`;
      `ring_sub k (ring_0 k)
         (ring_mul k
            (ring_sum k t
               (\i. ring_mul k ((m:num->B->A) j i) ((v:B->C->A) i d0)))
            ai)`;
      `(m:num->B->A) j`; `\i. (v:B->C->A) i d`] sumins) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_0; RING_MUL; RING_SUM]; REWRITE_TAC[]] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC rr2 THEN
    ASM_SIMP_TAC[RING_SUM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `t:B->bool`; `(m:num->B->A) j`; `\i. (v:B->C->A) i d`;
      `\i. (v:B->C->A) i d0`; `ring_mul k ai ((v:B->C->A) a d)`]
     sumsub) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[]] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `i:B` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `{j:num | j < n}`; `e:num->A`; `(\j. ring_0 k):num->A`;
        `\j. ring_sum k t
               (\i. ring_mul k ((m:num->B->A) j i) ((v:B->C->A) i d0))`;
        `ai:A`] sumsub) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_0; RING_SUM];
        REWRITE_TAC[]] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `ring_sum k {j | j < n}
          (\j. ring_mul k ((e:num->A) j) (ring_0 k)) = ring_0 k`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `t:B->bool`; `n:num`; `e:num->A`; `m:num->B->A`;
        `c:B->A`; `\i. (v:B->C->A) i d0`] sumpair) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC rr3 THEN
      EXISTS_TAC `(v:B->C->A) a d0` THEN ASM_SIMP_TAC[RING_SUM];
      SUBGOAL_THEN `~(i:B = a)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The same for Laurent series over a subfield: relations and independence.  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_RELATIONS_OVER_SUBFIELD = prove
 (`!(k:A ring) s (t:B->bool) x c.
     field k /\ s subfield_of k /\ FINITE t /\
     (!i. i IN t ==> x i IN laurent_over k s) /\
     (!i. i IN t ==> c i IN ring_carrier k) /\
     ring_sum (laurent_field k) t
       (\i. ring_mul (laurent_field k) (laurent_const k (c i)) (x i)) =
     ring_0(laurent_field k)
     ==> ?n (e:num->A) (m:num->B->A).
           (!j. j < n ==> e j IN ring_carrier k) /\
           (!j i. j < n /\ i IN t ==> m j i IN s) /\
           (!j. j < n
                ==> ring_sum (laurent_field k) t
                      (\i. ring_mul (laurent_field k)
                             (laurent_const k (m j i)) (x i)) =
                    ring_0(laurent_field k)) /\
           (!i. i IN t
                ==> c i = ring_sum k {j | j < n}
                            (\j. ring_mul k (e j) (m j i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LAURENT_OVER] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A->bool`; `t:B->bool`;
    `\i d. laurent_coeff k d
             ((x:B->((1->num)->A)#((1->num)->A)->bool) i)`;
    `c:B->A`] FIELD_RELATIONS_OVER_SUBFIELD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:B->A`;
      `x:B->((1->num)->A)#((1->num)->A)->bool`; `t:B->bool`]
     LAURENT_CONST_COMBINATION_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i IN t ==> (m:num->B->A) j i IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(m:num->B->A) j`;
    `x:B->((1->num)->A)#((1->num)->A)->bool`; `t:B->bool`]
   LAURENT_CONST_COMBINATION_EQ_0) THEN
  ASM_SIMP_TAC[]);;

the_interface := laurent_over_saved_interface;;
type_invention_error := laurent_over_saved_tie;;
