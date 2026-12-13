(* ========================================================================= *)
(* The norm formula for finite separable extensions of function fields.      *)
(*                                                                           *)
(* For l' finite and separable over l and a place v of l, ord_v N(x) is the  *)
(* sum of f(w) ord_w(x) over the places w of l' over v, for every x in l'    *)
(* (CURVE_ORD_NORM; x nonzero is not needed). The Galois case                *)
(* (CURVE_ORD_NORM_GALOIS) averages over the Galois group G: N(x) is the     *)
(* product of the s(x) (the library's ALGEBRA_TRACE_NORM_GALOIS), each s     *)
(* permutes the places over v, and their number times e f is [l':l] = |G|    *)
(* (CURVE_FUNDAMENTAL_IDENTITY_GALOIS, e and f being constant on the fibre). *)
(* The separable case passes to a Galois closure (GALOIS_CLOSURE_EXISTS,     *)
(* generic, built on the type C#num) through the tower formulas for e, f,    *)
(* ord and the norm. Hence the pushforward of the divisor of x is the        *)
(* divisor of N(x) (CURVE_DIVISOR_PUSHFORWARD_NORM), and principal divisors  *)
(* push forward to principal divisors                                        *)
(* (CURVE_PRINCIPAL_DIVISORS_PUSHFORWARD).                                   *)
(* ========================================================================= *)

needs "FLT/curvepushpull.ml";;

(* ------------------------------------------------------------------------- *)
(* The norm formula for Galois extensions                                    *)
(* ------------------------------------------------------------------------- *)

(* The order at a place of a finite product of nonzero elements              *)
let CURVE_ORD_RING_PRODUCT = prove
 (`!k l (h:A->B) w (s:K->bool) (f:K->B).
        curve_place (k,l) h w /\ FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier l /\ ~(f i = ring_0 l))
        ==> curve_ord l w (ring_product l s f) =
            isum s (\i. curve_ord l w (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; ISUM_CLAUSES] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[CURVE_ORD_1]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ith -> STRIP_TAC THEN MP_TAC ith) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_product l t (f:K->B) = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_PRODUCT_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; ISUM_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(f:K->B) a`; `ring_product l t (f:K->B)`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_PRODUCT]);;

let CURVE_FUNDAMENTAL_IDENTITY_GALOIS = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        galois_extension (l,l') j /\ curve_place (k,l) h v /\
        curve_place (k,l') (j o h) w /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> CARD {u | curve_place (k,l') (j o h) u /\
                      !x. x IN ring_carrier l ==> (j x IN u <=> x IN v)} *
            (ramification_index
              (subring_generated l v,subring_generated l' w) j
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
             residue_degree
              (subring_generated l v,subring_generated l' w) j
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
            extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY) THEN
  ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM NSUM_CONST] THEN
  MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `u:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `u:C->bool`]
    CURVE_RAMIFICATION_INDEX_GALOIS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `u:C->bool`]
    CURVE_INERTIA_DEGREE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* an element of the Galois group maps a place over v to a place over v *)
let CURVE_PLACE_GALOIS_IMAGE = prove
 (`!k l l' (h:A->B) (j:B->C) v s w.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        s IN group_carrier(galois_group(l,l') j) /\
        curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> curve_place (k,l') (j o h) (IMAGE s w) /\
            (!y. y IN ring_carrier l ==> (j y IN IMAGE s w <=> y IN v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism l' (s:C->C) /\
    (!y. y IN ring_carrier l ==> s((j:B->C) y) = j y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `s:C->C`;
                   `I:A->A`; `w:C->bool`] CURVE_PLACE_IMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM; o_THM];
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `s:C->C`; `w:C->bool`]
      CURVE_PLACE_RESTRICT_GALOIS) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* a sum over the places over v is invariant under the Galois group *)
let CURVE_FIBRE_ISUM_GALOIS = prove
 (`!k l l' (h:A->B) (j:B->C) v s (g:(C->bool)->int).
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        s IN group_carrier(galois_group(l,l') j)
        ==> isum {w | curve_place (k,l') (j o h) w /\
                      !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}
                 (\w. g(IMAGE s w)) =
            isum {w | curve_place (k,l') (j o h) w /\
                      !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)} g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP PERMUTES_INVERSES th) THEN
                       ASSUME_TAC(MATCH_MP PERMUTES_INJECTIVE th)) THEN
  SUBGOAL_THEN `(\w. (g:(C->bool)->int)(IMAGE (s:C->C) w)) = g o IMAGE s`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (s:C->C)`; `g:(C->bool)->int`;
                 `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                       !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}`]
    ISUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w1:C->bool`; `w2:C->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `s:C->C` INJECTIVE_IMAGE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:C->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:C->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC CURVE_PLACE_GALOIS_IMAGE THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN EXISTS_TAC `IMAGE (inverse s:C->C) w` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN ASM_REWRITE_TAC[IMAGE_ID];
      MATCH_MP_TAC CURVE_PLACE_GALOIS_IMAGE THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]]]);;

(* summing over the places over v a sum over the Galois group *)
let CURVE_FIBRE_ISUM_GALOIS_AVERAGE = prove
 (`!k l l' (h:A->B) (j:B->C) v (g:(C->bool)->int).
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v
        ==> isum {w | curve_place (k,l') (j o h) w /\
                      !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}
                 (\w. isum (group_carrier(galois_group(l,l') j))
                           (\s. g(IMAGE (inverse s) w))) =
            &(CARD(group_carrier(galois_group(l,l') j))) *
            isum {w | curve_place (k,l') (j o h) w /\
                      !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)} g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\w (s:C->C). (g:(C->bool)->int) (IMAGE (inverse s) w)`;
                 `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                       !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}`;
                 `group_carrier(galois_group(l:B ring,l':C ring) j)`]
    ISUM_SWAP) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM ISUM_CONST; FINITE_GALOIS_GROUP] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_FIBRE_ISUM_GALOIS THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]);;

(* e ord_v (N x) as a sum over the Galois group, at one place w over v *)
let CURVE_ORD_NORM_GALOIS_PLACE = prove
 (`!k l l' (h:A->B) (j:B->C) v w x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        galois_extension (l,l') j /\ curve_place (k,l) h v /\
        curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        x IN ring_carrier l' /\ ~(x = ring_0 l')
        ==> &(ramification_index
               (subring_generated l v,subring_generated l' w) j
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l v (algebra_norm (l,l') j x) =
            isum (group_carrier(galois_group(l,l') j))
                 (\s. curve_ord l' (IMAGE (inverse s) w) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `algebra_norm (l,l') (j:B->C) x`]
    CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `x:C`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(l:B ring,l':C ring) j)) /\
    !s. s IN group_carrier(galois_group(l,l') j)
        ==> (s:C->C) x IN ring_carrier l' /\ ~(s x = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN X_GEN_TAC `s:C->C` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l':C ring`; `l':C ring`; `s:C->C`; `x:C`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_MONOMORPHISM; GALOIS_GROUP_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`;
                 `group_carrier(galois_group(l:B ring,l':C ring) j)`;
                 `\s:C->C. s x`] CURVE_ORD_RING_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `inverse s:C->C`; `w:C->bool`]
    CURVE_PLACE_GALOIS_IMAGE) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `s:C->C`;
                 `IMAGE (inverse s:C->C) w`; `x:C`] CURVE_ORD_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN ASM_REWRITE_TAC[IMAGE_ID]);;

(* the sum over the places over v: n e ord_v (N x) = |G| sum ord_u x *)
let CURVE_ORD_NORM_GALOIS_SUM = prove
 (`!k l l' (h:A->B) (j:B->C) v w x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        galois_extension (l,l') j /\ curve_place (k,l) h v /\
        curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        x IN ring_carrier l' /\ ~(x = ring_0 l')
        ==> &(CARD {u | curve_place (k,l') (j o h) u /\
                        !y. y IN ring_carrier l ==> (j y IN u <=> y IN v)}) *
            (&(ramification_index
                (subring_generated l v,subring_generated l' w) j
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
             curve_ord l v (algebra_norm (l,l') j x)) =
            &(CARD(group_carrier(galois_group(l,l') j))) *
            isum {u | curve_place (k,l') (j o h) u /\
                      !y. y IN ring_carrier l ==> (j y IN u <=> y IN v)}
                 (\u. curve_ord l' u x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `\u:C->bool. curve_ord l' u (x:C)`]
    CURVE_FIBRE_ISUM_GALOIS_AVERAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM ISUM_CONST] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `u:C->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `u:C->bool`; `x:C`] CURVE_ORD_NORM_GALOIS_PLACE)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `u:C->bool`]
    CURVE_RAMIFICATION_INDEX_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* The norm formula for a finite Galois extension                            *)
let CURVE_ORD_NORM_GALOIS = prove
 (`!k l l' (h:A->B) (j:B->C) v x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        galois_extension (l,l') j /\ curve_place (k,l) h v /\
        x IN ring_carrier l'
        ==> curve_ord l v (algebra_norm (l,l') j x) =
            isum {w | curve_place (k,l') (j o h) w /\
                      !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}
                 (\w. &(residue_degree
                         (subring_generated l v,subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                      curve_ord l' w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:C = ring_0 l'` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0; INT_MUL_RZERO; ISUM_0] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `ring_0 l':C`]
      ALGEBRA_NORM_EQ_0) THEN
    ASM_SIMP_TAC[RING_0; CURVE_ORD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:C->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w0"))) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> ((j:B->C) y IN w0 <=> y IN v)`
  ASSUME_TAC THENL
   [REMOVE_THEN "w0" (SUBST1_TAC o SYM) THEN SET_TAC[];
    REMOVE_THEN "w0" (K ALL_TAC)] THEN
  TRANS_TAC EQ_TRANS
   `&(residue_degree (subring_generated l v,subring_generated l' w0)
       (j:B->C) {y | y IN w0 /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w0))}) *
    isum {w | curve_place (k,l') (j o (h:A->B)) w /\
              !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}
         (\w. curve_ord l' w x)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w0:C->bool`; `w:C->bool`]
      CURVE_INERTIA_DEGREE_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
  SUBGOAL_THEN
   `~(CARD {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
               !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)} = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `w0:C->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w0:C->bool`; `x:C`] CURVE_ORD_NORM_GALOIS_SUM)
                     THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w0:C->bool`]
    CURVE_FUNDAMENTAL_IDENTITY_GALOIS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w0:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC] THEN
  ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The norm formula for separable extensions; principal divisors             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A Galois closure of a finite separable extension                          *)
(* ------------------------------------------------------------------------- *)

(* separable_element depends on the map only on the carrier of k *)
let SEPARABLE_ELEMENT_EQ = prove
 (`!k l (h:A->B) h' x.
        ring_homomorphism (k,l) h /\
        (!a. a IN ring_carrier k ==> h' a = h a) /\ x IN ring_carrier l
        ==> (separable_element (k,l) h' x <=> separable_element (k,l) h x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[separable_element] THEN
  AP_TERM_TAC THEN REWRITE_TAC[minimal_polynomial] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `x:B`; `h:A->B`; `h':A->B`]
    ALGEBRAIC_OVER_EQ_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `p:(1->num)->A` THEN
  ASM_CASES_TAC `p IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
  ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
  ASM_REWRITE_TAC[]);;

(* A Galois closure of a finite separable extension (generic)                *)
let GALOIS_CLOSURE_EXISTS = prove
 (`!(j:B->C) l l'.
        finite_extension (l,l') j /\ separable_extension (l,l') j
        ==> ?(m:(C#num)ring) (i:C->C#num).
                finite_extension (l',m) i /\
                finite_extension (l,m) (i o j) /\
                galois_extension (l,m) (i o j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPEC `l':C ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:(C#num)ring` (X_CHOOSE_THEN `f:C->C#num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`j:B->C`; `f:C->C#num`; `l:B ring`; `l':C ring`;
                 `om:(C#num)ring`] FINITE_EXTENSION_NORMAL_CLOSURE) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C#num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "s") (CONJUNCTS_THEN2 (LABEL_TAC "e")
     STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC
   `N = subfield_generated om
          (IMAGE ((f:C->C#num) o (j:B->C)) (ring_carrier l) UNION s)` THEN
  MAP_EVERY EXISTS_TAC [`N:(C#num)ring`; `f:C->C#num`] THEN
  SUBGOAL_THEN `field_extension (l':C ring,N) (f:C->C#num)` ASSUME_TAC THENL
   [SUBGOAL_THEN `N = subfield_generated om (ring_carrier N:C#num->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "N" THEN
      REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "e" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `f:C->C#num`; `l:B ring`; `l':C ring`;
                   `N:(C#num)ring`] FINITE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s ==> separable_element (l,om) ((f:C->C#num) o (j:B->C)) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C#num` THEN DISCH_TAC THEN
    USE_THEN "s" (MP_TAC o C MATCH_MP (ASSUME `(x:C#num) IN s`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:C->C#num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC)))) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `ring_monomorphism (l',om) (e:C->C#num)` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `om:(C#num)ring`; `(e:C->C#num) o (j:B->C)`;
                   `(f:C->C#num) o (j:B->C)`; `(e:C->C#num) z`]
      SEPARABLE_ELEMENT_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l':C ring` THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`j:B->C`; `e:C->C#num`; `l:B ring`; `l':C ring`;
                   `om:(C#num)ring`; `z:C`]
      SEPARABLE_ELEMENT_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_SMT_TAC[separable_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,om) ((f:C->C#num) o (j:B->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l':C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(f:C->C#num) o (j:B->C)`; `l:B ring`; `om:(C#num)ring`;
                 `s:C#num->bool`]
    SEPARABLE_EXTENSION_GENERATED_BY_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  EXPAND_TAC "N" THEN MATCH_MP_TAC SUBRING_EQ_SUBFIELD_GENERATED THEN
  MATCH_MP_TAC FIELD_ALGEBRAIC_EXTENSION THEN
  ASM_SIMP_TAC[SEPARABLE_ELEMENT_IMP_ALGEBRAIC]);;

(* ------------------------------------------------------------------------- *)
(* The norm formula                                                          *)
(* ------------------------------------------------------------------------- *)

(* a sum over the places of m over v, grouped by their restrictions to l' *)
let CURVE_FIBRE_ISUM_TRANS = prove
 (`!k l l' m (h:A->B) (j:B->C) (i:C->D) v g.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        finite_extension (l',m) i /\ curve_place (k,l) h v
        ==> isum {u | curve_place (k,m) ((i o j) o h) u /\
                      !y. y IN ring_carrier l ==> ((i o j) y IN u <=> y IN v)}
                 g =
            isum {w | curve_place (k,l') (j o h) w /\
                      !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}
                 (\w. isum {u | curve_place (k,m) (i o j o h) u /\
                                !y. y IN ring_carrier l'
                                    ==> (i y IN u <=> y IN w)} g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l') (j:B->C) /\
    field_extension (l',m) (i:C->D) /\ algebraic_extension (l',m) i /\
    field_extension (k:A ring,l') (j o h) /\ finite_extension (l,m) (i o j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION;
                 FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
      MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `l':C ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:D->bool. {z | z IN ring_carrier l' /\ (i:C->D) z IN u}`;
    `g:(D->bool)->int`;
    `{u | curve_place (k,m) (((i:C->D) o (j:B->C)) o (h:A->B)) u /\
          !y. y IN ring_carrier l ==> ((i o j) y IN u <=> y IN v)}`;
    `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
          !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}`]
   ISUM_GROUP) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`;
                     `(i:C->D) o (j:B->C)`; `v:B->bool`]
        CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `u:D->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `m:D ring` THEN
      ASM_REWRITE_TAC[o_ASSOC];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:C->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `u:D->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM o_ASSOC] THEN
  ASM_CASES_TAC `curve_place (k,m) ((i:C->D) o (j:B->C) o (h:A->B)) u` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:C->bool) SUBSET ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      ASM_SMT_TAC[FIELD_EXTENSION_CARRIER];
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM SET_TAC[]]]);;

let CURVE_ORD_NORM = prove
 (`!k l l' (h:A->B) (j:B->C) v x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        x IN ring_carrier l'
        ==> curve_ord l v (algebra_norm (l,l') j x) =
            isum {w | curve_place (k,l') (j o h) w /\
                      !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}
                 (\w. &(residue_degree
                         (subring_generated l v,subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                      curve_ord l' w x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`] GALOIS_CLOSURE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(C#num)ring` (X_CHOOSE_THEN `i:C->C#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l') (j:B->C) /\
    field_extension (l',m) (i:C->C#num) /\
    field_extension (k:A ring,l') (j o h) /\
    separable_extension (l',m) i`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
      MP_TAC(ISPECL [`j:B->C`; `i:C->C#num`; `l:B ring`; `l':C ring`;
                     `m:(C#num)ring`] SEPARABLE_EXTENSION_INTERMEDIATE) THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION;
                   GALOIS_IMP_SEPARABLE_EXTENSION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:(C#num)ring`; `h:A->B`;
                 `(i:C->C#num) o (j:B->C)`; `v:B->bool`; `(i:C->C#num) x`]
    CURVE_ORD_NORM_GALOIS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `i:C->C#num`; `l:B ring`; `l':C ring`;
                 `m:(C#num)ring`; `x:C`] ALGEBRA_TRACE_NORM_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `algebra_norm (l,l') (j:B->C) x`;
                 `extension_degree (l',m) (i:C->C#num)`] CURVE_ORD_POW) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `m:(C#num)ring`;
                 `h:A->B`; `j:B->C`; `i:C->C#num`; `v:B->bool`;
                 `\u. &(residue_degree
                         (subring_generated l v,subring_generated m u)
                         ((i:C->C#num) o (j:B->C))
                         {y | y IN u /\
                              (y = ring_0 m \/ ~(ring_inv m y IN u))}) *
                      curve_ord m u ((i:C->C#num) x)`]
    CURVE_FIBRE_ISUM_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(INT_RING
   `!a b c n:int. ~(n = &0) /\ c = b * n ==> n * a = c ==> a = b`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_EQ; EXTENSION_DEGREE_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ISUM_RMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `m:(C#num)ring`;
                 `(j:B->C) o (h:A->B)`; `i:C->C#num`; `w:C->bool`]
    CURVE_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `m:(C#num)ring`;
                 `(j:B->C) o (h:A->B)`; `i:C->C#num`; `w:C->bool`]
    CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_ISUM; GSYM ISUM_LMUL] THEN DISCH_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `u:C#num->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `m:(C#num)ring`;
                 `h:A->B`; `j:B->C`; `i:C->C#num`; `v:B->bool`; `w:C->bool`;
                 `u:C#num->bool`] CURVE_INERTIA_DEGREE_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `m:(C#num)ring`;
                 `(j:B->C) o (h:A->B)`; `i:C->C#num`; `w:C->bool`;
                 `u:C#num->bool`; `x:C`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_MUL_AC]);;

let CURVE_ORD_NORM_ZERO = prove
 (`!k l l' (h:A->B) (j:B->C) v x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        x IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> curve_ord l' w x = &0)
        ==> curve_ord l v (algebra_norm (l,l') j x) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `x:C`] CURVE_ORD_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Pushforward of principal divisors                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PUSHFORWARD_NORM = prove
 (`!k l l' (h:A->B) (j:B->C) x d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ x IN ring_carrier l' /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
        (!w. curve_place (k,l') (j o h) w ==> dest_frag d w = curve_ord l' w x)
        ==> (!v. curve_place (k,l) h v
                 ==> dest_frag (curve_divisor_pushforward (l,l') j d) v =
                     curve_ord l v (algebra_norm (l,l') j x)) /\
            (!d1. d1 IN group_carrier
                         (free_abelian_group {v | curve_place (k,l) h v}) /\
                  (!v. curve_place (k,l) h v
                       ==> dest_frag d1 v =
                           curve_ord l v (algebra_norm (l,l') j x))
                  ==> curve_divisor_pushforward (l,l') j d = d1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `x:C`] CURVE_ORD_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_APPLY] THEN
    SUBGOAL_THEN
     `!w. ({z | z IN ring_carrier l /\ (j:B->C) z IN w} = v <=>
           !y. y IN ring_carrier l ==> (j y IN w <=> y IN v))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier l` MP_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP]; SET_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `isum {w | w IN frag_support d /\
                !y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)}
           (\w. &(residue_degree
                   (subring_generated l v,subring_generated l' w) j
                   {y | y IN w /\
                        (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                curve_ord l' w x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
        EXISTS_TAC `d:(C->bool)frag` THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `dest_frag d (w:C->bool) = &0` MP_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
          ASM_REWRITE_TAC[frag_support; IN_ELIM_THM];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[INT_MUL_RZERO]];
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:C->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `{z | z IN ring_carrier l /\ (j:B->C) z IN w} = v`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
        EXISTS_TAC `d:(C->bool)frag` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_ACCEPT_TAC INT_MUL_SYM];
    DISCH_TAC THEN X_GEN_TAC `d1:(B->bool)frag` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `curve_divisor_pushforward (l,l') (j:B->C) d`;
                   `d1:(B->bool)frag`] CURVE_DIVISOR_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CURVE_DIVISOR_PUSHFORWARD_DIVISOR THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]]);;

(* For separable extensions                                                  *)
let CURVE_PRINCIPAL_DIVISORS_PUSHFORWARD = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        d IN curve_principal_divisors (k,l') (j o h)
        ==> curve_divisor_pushforward (l,l') j d IN
            curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:C` STRIP_ASSUME_TAC))))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_PUSHFORWARD_DIVISOR THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  EXISTS_TAC `algebra_norm (l,l') (j:B->C) x` THEN
  ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; ALGEBRA_NORM_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `x:C`; `d:(C->bool)frag`] CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
  ASM_SIMP_TAC[]);;
