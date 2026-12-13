(* ========================================================================= *)
(* Finite extensions of local fields.                                        *)
(*                                                                           *)
(* A finite extension of a local field of characteristic zero is a local     *)
(* field whose integers are the integral closure                             *)
(* (LOCAL_FIELD_FINITE_EXTENSION); so a subfield of an algebraic closure c   *)
(* of k that is finite over k is a local field with algebraic closure c      *)
(* (LOCAL_FIELD_INTERMEDIATE_CLOSURE). The degree of a finite extension is   *)
(* the product of the ramification index and the residue degree              *)
(* (LOCAL_EXTENSION_DEGREE). The canonical isomorphism local_fraction_map k  *)
(* from fraction_ring(local_integers k) onto k carries the theorems about    *)
(* extensions of the field of fractions of a complete discrete valuation     *)
(* ring over to extensions of k. The last section does the same for the      *)
(* theorems about finite extensions of padic_number_field p, which speak of  *)
(* the integral closure of the p-adic integers (LOCAL_FIELD_PADIC_SETTING).  *)
(* ========================================================================= *)

needs "ANT/local_fields.ml";;
needs "FLT/localfield_brauer.ml";;
needs "FLT/localfield_qbarp.ml";;

(* ------------------------------------------------------------------------- *)
(* A finite extension of a local field of characteristic zero is a local     *)
(* field, and its integers are the integral closure.                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_FINITE_EXTENSION = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ ring_char k = 0 /\ finite_extension (k,l) h
        ==> local_field l /\ ring_char l = 0 /\
            ring_carrier(local_integers l) =
            {x | integral_element (local_integers k,l) h x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = local_integers (k:A ring)` THEN
  ABBREV_TAC
   `ph = fraction_field_map (r:A ring,fraction_ring r)
          (ring_fractionate r {a | ring_regular r a}) (k:A ring) I` THEN
  SUBGOAL_THEN `field_of_fractions (r:A ring,k) I` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_OF_FRACTIONS_LOCAL_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions (r:A ring,fraction_ring r)
                       (ring_fractionate r {a | ring_regular r a})`
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (fraction_ring r,k:A ring) ph /\
    (!a. a IN ring_carrier r
         ==> ph(ring_fractionate r {a | ring_regular r a} a) = a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`r:A ring`; `fraction_ring (r:A ring)`;
        `ring_fractionate (r:A ring) {a | ring_regular r a}`;
        `k:A ring`; `I:A->A`] FRACTION_FIELD_MAP) THEN
      ASM_REWRITE_TAC[I_THM] THEN
      ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `(h:A->B) o (ph:(A#A->bool)->A)`;
                 `local_maximal_ideal (k:A ring)`]
        COMPLETE_DVR_FINITE_EXTENSION_INTEGERS) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `k:A ring` LOCAL_FIELD_COMPLETE_DVR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "r" THEN
      REWRITE_TAC[local_integers; RING_CHAR_SUBRING_GENERATED] THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
      ASM_MESON_TAC[LOCAL_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,l:B ring) h` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[local_integers] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SMT_TAC[finite_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (((h:A->B) o (ph:(A#A->bool)->A)) o
             ring_fractionate r {a | ring_regular r a}) a = h a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (r:A ring,l:B ring)
          ((h o (ph:(A#A->bool)->A)) o
           ring_fractionate r {a | ring_regular r a}) x} =
    {x | integral_element (r,l) h x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated l {x | integral_element (r:A ring,l:B ring) h x}`;
    `l:B ring`; `I:B->B`; `m':B->bool`] LOCAL_FIELD_FIELD_OF_FRACTIONS) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_SUBRING_GENERATED];
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A subfield of an algebraic closure c of k that is finite over k is a      *)
(* local field of characteristic zero with algebraic closure c.              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_INTERMEDIATE_CLOSURE = prove
 (`!(k:A ring) (c:B ring) j e'.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e' subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e' /\
        finite_extension(k,subfield_generated c e') j
        ==> local_field(subfield_generated c e') /\
            ring_char(subfield_generated c e') = 0 /\
            algebraic_closure(subfield_generated c e',c) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (c:B ring) e'`; `j:A->B`]
    LOCAL_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[algebraic_closure] THEN
  MP_TAC(ISPECL [`j:A->B`; `I:B->B`; `k:A ring`;
                 `subfield_generated (c:B ring) e'`; `c:B ring`]
    ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[finite_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The canonical isomorphism from the fraction ring of the integers of a     *)
(* local field k onto k. It transfers statements about extensions of         *)
(* fraction_ring(local_integers k) to statements about extensions of k.      *)
(* ------------------------------------------------------------------------- *)

let local_fraction_map = new_definition
 `local_fraction_map (k:A ring) =
        fraction_field_map
         (local_integers k,fraction_ring(local_integers k))
         (ring_fractionate (local_integers k)
                           {a | ring_regular (local_integers k) a})
         k I`;;

let LOCAL_FRACTION_MAP = prove
 (`!k:A ring.
        local_field k
        ==> ring_isomorphism (fraction_ring(local_integers k),k)
                             (local_fraction_map k) /\
            (!a. a IN ring_carrier(local_integers k)
                 ==> local_fraction_map k
                      (ring_fractionate (local_integers k)
                         {a | ring_regular (local_integers k) a} a) = a)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[local_fraction_map] THEN
  SUBGOAL_THEN `field_of_fractions (local_integers (k:A ring),k) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_LOCAL_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions
     (local_integers (k:A ring),fraction_ring(local_integers k))
     (ring_fractionate (local_integers k)
                       {a | ring_regular (local_integers k) a})`
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`local_integers (k:A ring)`; `fraction_ring (local_integers (k:A ring))`;
      `ring_fractionate (local_integers (k:A ring))
                        {a | ring_regular (local_integers k) a}`;
      `k:A ring`; `I:A->A`] FRACTION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]]);;

let IMAGE_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (h:A->B).
        local_field k
        ==> IMAGE (h o local_fraction_map k)
                  (ring_carrier(fraction_ring(local_integers k))) =
            IMAGE h (ring_carrier k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IMAGE_o] THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LOCAL_FRACTION_MAP) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  SIMP_TAC[ring_epimorphism]);;

let GALOIS_GROUP_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k
        ==> galois_group (fraction_ring(local_integers k),l)
                         (h o local_fraction_map k) =
            galois_group (k,l) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN
  ASM_SIMP_TAC[IMAGE_LOCAL_FRACTION_MAP]);;

let EXTENSION_DEGREE_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k
        ==> extension_degree (fraction_ring(local_integers k),l)
                             (h o local_fraction_map k) =
            extension_degree (k,l) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  ASM_SIMP_TAC[IMAGE_LOCAL_FRACTION_MAP]);;

let FINITE_EXTENSION_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ finite_extension (k,l) h
        ==> finite_extension (fraction_ring(local_integers k),l)
                             (h o local_fraction_map k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
  ASM_SIMP_TAC[LOCAL_FRACTION_MAP; LOCAL_FIELD_IMP_FIELD]);;

let GALOIS_EXTENSION_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> galois_extension (fraction_ring(local_integers k),l)
                             (h o local_fraction_map k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(h:A->B) o local_fraction_map (k:A ring)`;
    `fraction_ring(local_integers (k:A ring))`; `l:B ring`]
   GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_SIMP_TAC[FINITE_EXTENSION_LOCAL_FRACTION_MAP;
               GALOIS_GROUP_LOCAL_FRACTION_MAP;
               EXTENSION_DEGREE_LOCAL_FRACTION_MAP] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD]);;

let LOCAL_INTEGERS_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ ring_char k = 0 /\ finite_extension (k,l) h
        ==> subring_generated l
             {x | integral_element (local_integers k,l)
                   ((h o local_fraction_map k) o
                    ring_fractionate (local_integers k)
                      {a | ring_regular (local_integers k) a}) x} =
            local_integers l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (local_integers (k:A ring),l:B ring) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[local_integers] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SMT_TAC[finite_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (local_integers (k:A ring),l:B ring)
          ((h o local_fraction_map k) o
           ring_fractionate (local_integers k)
             {a | ring_regular (local_integers k) a}) x} =
    {x | integral_element (local_integers k,l) h x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[o_THM; LOCAL_FRACTION_MAP];
      DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    LOCAL_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  REWRITE_TAC[LOCAL_INTEGERS_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Finite extensions of the p-adic numbers are local fields.                 *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_PADIC_FINITE_EXTENSION = prove
 (`!p (k:A ring) h.
        prime p /\ finite_extension (padic_number_field p,k) h
        ==> local_field k /\ ring_char k = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_number_field p`; `k:A ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->A`]
        LOCAL_FIELD_FINITE_EXTENSION) THEN
  ASM_SIMP_TAC[LOCAL_FIELD_PADIC_NUMBER_FIELD; PADIC_NUMBER_FIELD_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* Ramification index and residue degree of an extension of local fields.    *)
(* ------------------------------------------------------------------------- *)

let local_ramification_index = new_definition
 `local_ramification_index (k:A ring,l:B ring) (h:A->B) =
        ramification_index (local_integers k,local_integers l) h
                           (local_maximal_ideal l)`;;

let local_residue_degree = new_definition
 `local_residue_degree (k:A ring,l:B ring) (h:A->B) =
        residue_degree (local_integers k,local_integers l) h
                       (local_maximal_ideal l)`;;

let RAMIFICATION_INDEX_EQ = prove
 (`!(r:A ring) (s:B ring) g g' P.
        (!x. x IN ring_carrier r ==> g x = g' x)
        ==> ramification_index (r,s) g P = ramification_index (r,s) g' P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ramification_index] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let RESIDUE_DEGREE_EQ = prove
 (`!(r:A ring) (s:B ring) g g' P.
        (!x. x IN ring_carrier r ==> g x = g' x)
        ==> residue_degree (r,s) g P = residue_degree (r,s) g' P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[residue_degree] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_SMT_TAC[]);;

let LOCAL_RAMIFICATION_RESIDUE_DEGREE = prove
 (`!(k:A ring) (l:B ring) h t.
        local_field k /\ ring_char k = 0 /\ finite_extension (k,l) h /\
        local_uniformizer k t
        ==> 0 < local_ramification_index (k,l) h /\
            0 < local_residue_degree (k,l) h /\
            local_ramification_index (k,l) h * local_residue_degree (k,l) h =
            extension_degree (k,l) h /\
            CARD(ring_carrier(local_residue_field l)) =
            CARD(ring_carrier(local_residue_field k)) EXP
            (local_residue_degree (k,l) h) /\
            ideal_generated (local_integers l) {h t} =
            ideal_pow (local_integers l) (local_maximal_ideal l)
                      (local_ramification_index (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    LOCAL_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FINITE_EXTENSION_LOCAL_FRACTION_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_LOCAL_FRACTION_MAP] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->B`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [local_uniformizer]) THEN
  MP_TAC(ISPECL
   [`local_integers (k:A ring)`; `l:B ring`;
    `(h:A->B) o local_fraction_map (k:A ring)`;
    `extension_degree (k:A ring,l:B ring) h`; `b:num->B`;
    `local_maximal_ideal (k:A ring)`; `t:A`]
   COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA) THEN
  ASM_SIMP_TAC[LOCAL_FIELD_COMPLETE_DVR; LOCAL_INTEGERS_LOCAL_FRACTION_MAP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    SUBGOAL_THEN `ring_char(fraction_ring(local_integers (k:A ring))) = 0`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`fraction_ring(local_integers (k:A ring))`; `k:A ring`]
        ISOMORPHIC_RING_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[isomorphic_ring] THEN
      EXISTS_TAC `local_fraction_map (k:A ring)` THEN
      ASM_SIMP_TAC[LOCAL_FRACTION_MAP];
      REWRITE_TAC[NUMBER_RULE `0 divides n <=> n = 0`] THEN
      ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; finite_extension]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:B->bool` (X_CHOOSE_THEN `e:num`
    (X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `M = local_maximal_ideal (l:B ring)` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_LOCAL_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(local_integers k)
        ==> (((h:A->B) o local_fraction_map (k:A ring)) o
             ring_fractionate (local_integers k)
               {a | ring_regular (local_integers k) a}) a = h a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[o_THM; LOCAL_FRACTION_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `local_ramification_index (k:A ring,l:B ring) h = e /\
    local_residue_degree (k,l) h = f`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[local_ramification_index; local_residue_degree] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RAMIFICATION_INDEX_EQ; MATCH_MP_TAC RESIDUE_DEGREE_EQ] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[local_residue_field] THEN
  UNDISCH_TAC
   `ideal_generated (local_integers (l:B ring))
     {((h:A->B) o local_fraction_map (k:A ring))
      (ring_fractionate (local_integers k)
        {a | ring_regular (local_integers k) a} t)} =
    ideal_pow (local_integers l) (local_maximal_ideal l) e` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let LOCAL_EXTENSION_DEGREE = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ ring_char k = 0 /\ finite_extension (k,l) h
        ==> extension_degree (k,l) h =
            local_ramification_index (k,l) h * local_residue_degree (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:A`]
    LOCAL_RAMIFICATION_RESIDUE_DEGREE) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bridges to the p-adic setting of the work files, which speak of the       *)
(* integral closure of the p-adic integers in a finite extension of Q_p.     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_INTEGERS_PADIC_FINITE_EXTENSION = prove
 (`!p (k:A ring) h.
        prime p /\ finite_extension (padic_number_field p,k) h
        ==> local_integers k =
            subring_generated k
             {x | integral_element (padic_integer_ring p,k)
                    (h o padic_integer_inclusion p) x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `k:A ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->A`]
   PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `r = subring_generated (k:A ring)
         {x | integral_element (padic_integer_ring p,k)
                ((h:((num->int->bool)#(num->int->bool)->bool)->A) o
                 padic_integer_inclusion p) x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:A ring`; `I:A->A`; `m:A->bool`]
    LOCAL_INTEGER_SUBRING_FIELD_OF_FRACTIONS) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP LOCAL_INTEGERS_UNIQUE) THEN
  EXPAND_TAC "r" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED]);;

let LOCAL_UNIFORMIZER_MAXIMAL_IDEAL = prove
 (`!(k:A ring) t.
        local_field k
        ==> (local_uniformizer k t <=>
             t IN ring_carrier(local_integers k) /\
             maximal_ideal (local_integers k)
                           (ideal_generated (local_integers k) {t}))`,
  SIMP_TAC[local_uniformizer; MAXIMAL_IDEAL_LOCAL_INTEGERS]);;

let LOCAL_RESIDUE_FIELD_CARD = prove
 (`!k:A ring.
        local_field k
        ==> ?a. 0 < a /\
                CARD(ring_carrier(local_residue_field k)) =
                ring_char(local_residue_field k) EXP a`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LT_NZ] THEN
  MATCH_MP_TAC FINITE_FIELD_CARD_CHAR_POWER THEN
  ASM_SIMP_TAC[FIELD_LOCAL_RESIDUE_FIELD; FINITE_LOCAL_RESIDUE_FIELD]);;

let LOCAL_FIELD_PADIC_SETTING = prove
 (`!k:A ring.
        local_field k /\ ring_char k = 0
        ==> ?q h a.
              prime q /\
              finite_extension (padic_number_field q,k) h /\
              subring_generated k
               {x | integral_element (padic_integer_ring q,k)
                      (h o padic_integer_inclusion q) x} =
              local_integers k /\
              0 < a /\
              CARD(ring_carrier(local_residue_field k)) = q EXP a`,
  GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `ring_char(local_residue_field (k:A ring))` THEN
  MP_TAC(SPEC `k:A ring` LOCAL_FIELD_FINITE_OVER_PADIC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:((num->int->bool)#(num->int->bool)->bool)->A` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` LOCAL_RESIDUE_FIELD_CARD) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_LOCAL_RESIDUE_CHAR] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LOCAL_INTEGERS_PADIC_FINITE_EXTENSION THEN
  ASM_SIMP_TAC[PRIME_LOCAL_RESIDUE_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* The same setting for a given embedding of the p-adic numbers.             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_PADIC_FINITE_EXTENSION_SETTING = prove
 (`!q (k:A ring) h.
        prime q /\ finite_extension (padic_number_field q,k) h
        ==> local_field k /\ ring_char k = 0 /\
            subring_generated k
             {x | integral_element (padic_integer_ring q,k)
                    (h o padic_integer_inclusion q) x} =
            local_integers k /\
            ?a. 0 < a /\
                CARD(ring_carrier(local_residue_field k)) = q EXP a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->A`]
    LOCAL_FIELD_PADIC_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->A`]
    LOCAL_INTEGERS_PADIC_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->A`;
                 `local_maximal_ideal (k:A ring)`]
    PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[GSYM local_residue_field] THEN
  ASM_SIMP_TAC[MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL]);;
