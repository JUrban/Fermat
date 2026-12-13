(* ========================================================================= *)
(* The norm at a split place of a finite extension of a discrete valuation   *)
(* ring, for an element with integral residues at the other places.          *)
(*                                                                           *)
(* Notation of FLT/mg_valnorm_split.ml and mg_valnorm_integral.ml:           *)
(* h : k -> l a finite extension of fields, v a valuation subring of k that  *)
(* is a DVR with a generator p of its maximal ideal, the integral closure of *)
(* v in l finite over v, w1 a split place of l over v (w1 = h(v) + h(p) w1), *)
(* s a subring of v that holds p v.                                          *)
(*                                                                           *)
(* VALUATION_SUBRING_NORM_SPLIT_PLACE_RESIDUES: let g be a unit of every     *)
(* valuation subring of l over v, with g = h(g0) modulo h(p) w1, and with    *)
(* g u^n = ct modulo the nonunits at every other place w, for a unit u and   *)
(* an element ct of w that satisfies a monic relation over s modulo the      *)
(* nonunits. Then Nm(g) b^n = (g0 + p b1) x with b and x units of v, b1 in   *)
(* v, and x integral over s. (At l = k there is no other place, x = 1 and    *)
(* the statement is g = g0 + p b1.)                                          *)
(*                                                                           *)
(* The proof: y1 = 1 + (h(g0) - 1) e for the element e of the split place    *)
(* (1 modulo h(p) at w1, 0 modulo h(p) elsewhere) has norm g0 modulo p       *)
(* (VALUATION_SUBRING_NORM_SPLIT_PLACE); rho (approximation: 1 at w1, u at   *)
(* the other places) is a unit everywhere, so its norm b is a unit of v      *)
(* (VALUATION_SUBRING_UNIT_NORM); x3 = g rho^n / y1 is a unit everywhere, is *)
(* 1 at w1 and ct at the other places, so its norm is a unit of v and is     *)
(* integral over s (VALUATION_SUBRING_NORM_UNIT_RESIDUES, from               *)
(* VALUATION_SUBRING_NORM_INTEGRAL_RESIDUES); and g rho^n = y1 x3.           *)
(*                                                                           *)
(* Small lemmas on the nonunits of a valuation subring go with it: an        *)
(* element congruent to one that is not a nonunit is not a nonunit; the      *)
(* image of the uniformizer is a nonunit of every place over v; powers of    *)
(* congruent elements are congruent; the nonunits are a prime ideal.         *)
(*                                                                           *)
(* The maximal ideal of a valuation subring w of l is written in place:      *)
(* {x | x IN w /\ (x = ring_0 l \/ ~(ring_inv l x IN w))}. The texts are     *)
(* read under prioritize_num with type_invention_error on; the interface is  *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_valnorm_residues_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_valnorm_integral.ml";;
type_invention_error := mg_valnorm_residues_saved_tie;;

let mg_valnorm_residues_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Units of the integral closure and their norms.                            *)
(* ------------------------------------------------------------------------- *)

(* An element that lies with its inverse in every valuation subring of l     *)
(* over v has a unit of v as its norm.                                       *)
let VALUATION_SUBRING_UNIT_NORM = prove
 (`!(h:A->B) k l v x.
        finite_extension(k,l) h /\ valuation_subring k v /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
             ==> x IN w /\ ring_inv l x IN w)
        ==> algebra_norm (k,l) h x IN v /\
            ring_inv k (algebra_norm (k,l) h x) IN v /\
            ~(algebra_norm (k,l) h x = ring_0 k)`,
  let lemN = prove
   (`!(r:A ring) (k:A ring) (l:B ring) h g x.
        ring_homomorphism(r,k) h /\ finite_extension(k,l) g /\
        integral_element (r,l) (g o h) x
        ==> integral_element (r,k) h (algebra_norm (k,l) g x)`,
    SIMP_TAC[ALGEBRA_TRACE_NORM_INTEGRAL]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "xw"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `integral_element (subring_generated k (v:A->bool),l) (h:A->B) x /\
    integral_element (subring_generated k v,l) h (ring_inv l x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_INTEGRAL_EXTENSIONS; RING_INV] THEN
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated k (v:A->bool),k) (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k,l) (h:A->B) x IN v /\
    algebra_norm (k,l) h (ring_inv l x) IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemN THEN ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k,l) (h:A->B) (ring_inv l x) =
    ring_inv k (algebra_norm (k,l) h x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_NORM_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`; `0`]
      ALGEBRA_NORM_POW) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`;
                   `ring_inv l (x:B)`] ALGEBRA_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; ring_pow; RING_INV_0;
                 RING_MUL_LZERO; RING_0] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL]]);;

(* An element of a valuation subring that is congruent modulo the nonunits   *)
(* to an element that is not a nonunit is not a nonunit.                     *)
let VALUATION_SUBRING_CONGRUENT_UNIT = prove
 (`!(l:B ring) w x y.
        valuation_subring l w /\ x IN w /\ y IN w /\
        ring_sub l x y IN
        {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
        ~(y IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> ~(x IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`,
  let lemma1 = prove
   (`!l x y:B.
        x IN ring_carrier l /\ y IN ring_carrier l
        ==> y = ring_add l x (ring_neg l (ring_sub l x y))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
  ABBREV_TAC
   `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}` THEN
  DISCH_THEN(fun th -> EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["ws"; "mw"; "m0"; "m1"; "mneg"; "madd"; "mmul"; "mmur"]
   (CONJUNCTS th))) THEN
  STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((y:B) IN m)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:B`; `y:B`] lemma1) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "madd" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* The image of the uniformizer is a nonunit of every valuation subring of   *)
(* l over v.                                                                 *)
let VALUATION_SUBRING_OVER_UNIFORMIZER_NONUNIT = prove
 (`!(h:A->B) k l v p w.
        field_extension(k,l) h /\ v subring_of k /\ p IN v /\
        ~(ring_inv k p IN v) /\ valuation_subring l w /\
        (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
        ==> h p IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; "PN"; ""; "O"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ ring_inv k p IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    SIMP_TAC[RING_INV] THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (ASSUME `(p:A) IN ring_carrier k`))]) THEN
  USE_THEN "O" (fun th -> ASM_SIMP_TAC[th]));;

(* Powers of congruent elements are congruent modulo the nonunits.           *)
let VALUATION_SUBRING_POW_CONGRUENT = prove
 (`!(l:B ring) w x y n.
        valuation_subring l w /\ x IN w /\ y IN w /\
        ring_sub l x y IN
        {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
        ==> ring_sub l (ring_pow l x n) (ring_pow l y n) IN
            {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`,
  let lemma1 = prove
   (`!l x xa y ya:B.
        x IN ring_carrier l /\ xa IN ring_carrier l /\
        y IN ring_carrier l /\ ya IN ring_carrier l
        ==> ring_sub l (ring_mul l x xa) (ring_mul l y ya) =
            ring_add l (ring_mul l x (ring_sub l xa ya))
                       (ring_mul l ya (ring_sub l x y))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
  ABBREV_TAC
   `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}` THEN
  DISCH_THEN(fun th -> EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["ws"; "mw"; "m0"; "m1"; "mneg"; "madd"; "mmul"; "mmur"]
   (CONJUNCTS th))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [ASM_SIMP_TAC[RING_SUB_REFL; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:B`; `ring_pow l (x:B) n`; `y:B`;
                 `ring_pow l (y:B) n`] lemma1) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "madd" MATCH_MP_TAC THEN CONJ_TAC THEN
  USE_THEN "mmul" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_POW]);;

(* The nonunits of a valuation subring are a prime ideal: products and       *)
(* powers of elements that are not nonunits are not nonunits.                *)
let VALUATION_SUBRING_NONUNITS_PRIME = prove
 (`!(l:B ring) w a b.
        valuation_subring l w /\ a IN w /\ b IN w /\
        ~(a IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}) /\
        ~(b IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> ~(ring_mul l a b IN
              {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`,
  let lemma1 = prove
   (`!l a b:B.
        field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
        ~(a = ring_0 l)
        ==> ring_mul l (ring_inv l a) (ring_mul l a b) = b`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[IN_ELIM_THM]) (LABEL_TAC "nb"))))) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [valuation_subring]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
  ABBREV_TAC
   `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}` THEN
  DISCH_THEN(fun th -> EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["ws"; "mw"; "m0"; "m1"; "mneg"; "madd"; "mmul"; "mmur"]
   (CONJUNCTS th))) THEN
  DISCH_TAC THEN REMOVE_THEN "nb" MP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `a:B`; `b:B`] lemma1) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "mmul" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let VALUATION_SUBRING_NONUNITS_PRIME_POW = prove
 (`!(l:B ring) w a n.
        valuation_subring l w /\ a IN w /\
        ~(a IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> ~(ring_pow l a n IN
              {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    SIMP_TAC[];
    MATCH_MP_TAC VALUATION_SUBRING_NONUNITS_PRIME THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_MESON_TAC[valuation_subring]]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a unit of the integral closure that is 1 at one place and has *)
(* integral residues over s at the others.                                   *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_NORM_UNIT_RESIDUES = prove
 (`!(h:A->B) k l v p s w1 x.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {y | integral_element (subring_generated k v,l) h y}) h /\
        p IN v /\ ~(ring_inv k p IN v) /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        s subring_of k /\ s SUBSET v /\
        (!b. b IN v ==> ring_mul k p b IN s) /\
        x IN ring_carrier l /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
             ==> x IN w /\
                 ~(x IN {z | z IN w /\
                             (z = ring_0 l \/ ~(ring_inv l z IN w))})) /\
        valuation_subring l w1 /\
        (!c. c IN ring_carrier k ==> (h c IN w1 <=> c IN v)) /\
        ring_sub l x (ring_1 l) IN
        {z | z IN w1 /\ (z = ring_0 l \/ ~(ring_inv l z IN w1))} /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v)) /\
             ~(w = w1)
             ==> ?ct m c.
                    ct IN w /\
                    ring_sub l x ct IN
                    {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
                    (!i. i < m ==> c i IN s) /\
                    ring_add l (ring_pow l ct m)
                      (ring_sum l {i | i < m}
                         (\i. ring_mul l (h(c i)) (ring_pow l ct i))) IN
                    {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> algebra_norm (k,l) h x IN v /\
            ring_inv k (algebra_norm (k,l) h x) IN v /\
            ~(algebra_norm (k,l) h x = ring_0 k) /\
            integral_element (subring_generated k s,k) I
              (algebra_norm (k,l) h x)`,
  let lemma1 = prove
   (`!l x a:B.
        x IN ring_carrier l /\ a IN ring_carrier l
        ==> ring_add l (ring_mul l x (ring_1 l))
              (ring_add l (ring_0 l)
                 (ring_mul l (ring_neg l a) (ring_1 l))) =
            ring_sub l x a`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "PN"; "P"; ""; "sv"; "PV"; ""; "XU"; ""; "O1"; "x1";
    "XR"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!a:A. a IN s ==> a IN ring_carrier k /\ a IN v`
  (LABEL_TAC "sk") THENL
   [USE_THEN "sv" (fun sv -> MESON_TAC
     [sv; SUBSET; SUBRING_OF_IMP_SUBSET; ASSUME `(s:A->bool) subring_of k`]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> (x:B) IN w /\ ~(x = ring_0 l) /\ ring_inv l x IN w`
  (LABEL_TAC "XV") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "XU" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ d ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_UNIT_NORM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "XV" (MP_TAC o SPEC `w1:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      GEN_TAC THEN DISCH_THEN(fun th ->
        USE_THEN "XV" (fun xv -> MP_TAC(MATCH_MP xv th))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                 `s:A->bool`; `x:B`]
    VALUATION_SUBRING_NORM_INTEGRAL_RESIDUES) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_INTEGRAL_EXTENSIONS] THEN
    GEN_TAC THEN DISCH_THEN(fun th ->
      USE_THEN "XV" (fun xv -> MP_TAC(MATCH_MP xv th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `w:B->bool = w1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY EXISTS_TAC [`1`; `\i:num. ring_neg k (ring_1 k:A)`] THEN
    BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l (ring_pow l x 1)
        (ring_sum l {i | i < 1}
           (\i. ring_mul l ((h:A->B) (ring_neg k (ring_1 k)))
                           (ring_pow l x i))) =
      ring_sub l x (ring_1 l)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[num_CONV `1`; RING_SUM_CLAUSES_NUMSEG_LT; ring_pow] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_NEG th; MATCH_MP RING_HOMOMORPHISM_1 th;
      RING_1; RING_MUL; RING_NEG]) THEN
    MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  USE_THEN "XR" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ct:B` (X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `c:num->A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `w:B->bool`; `x:B`; `ct:B`; `m:num`;
    `\i:num. (h:A->B) (c i)`] VALUATION_SUBRING_MONIC_RELATION_CONGRUENT)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "XV" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->A) i IN s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "sk" (MP_TAC o SPEC `(c:num->A) i`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm of an element g that is h(g0) modulo h(p) at the split place w1  *)
(* and, at every other place, a unit with g u^n = ct modulo the nonunits for *)
(* a unit u and a ct with an integral residue over s.                        *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_NORM_SPLIT_PLACE_RESIDUES = prove
 (`!(h:A->B) k l v p w1 s g g0 n.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {y | integral_element (subring_generated k v,l) h y}) h /\
        p IN v /\ ~(ring_inv k p IN v) /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        valuation_subring l w1 /\
        (!c. c IN ring_carrier k ==> (h c IN w1 <=> c IN v)) /\
        (!z. z IN w1
             ==> ?z0 z1. z0 IN v /\ z1 IN w1 /\
                         z = ring_add l (h z0) (ring_mul l (h p) z1)) /\
        s subring_of k /\ s SUBSET v /\
        (!b. b IN v ==> ring_mul k p b IN s) /\
        g0 IN v /\ g IN ring_carrier l /\
        (?z. z IN w1 /\ g = ring_add l (h g0) (ring_mul l (h p) z)) /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
             ==> g IN w /\
                 ~(g IN {z | z IN w /\
                             (z = ring_0 l \/ ~(ring_inv l z IN w))})) /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v)) /\
             ~(w = w1)
             ==> ?u ct m c.
                    u IN w /\
                    ~(u IN {z | z IN w /\
                                (z = ring_0 l \/ ~(ring_inv l z IN w))}) /\
                    ct IN w /\ (!i. i < m ==> c i IN s) /\
                    ring_add l (ring_pow l ct m)
                      (ring_sum l {i | i < m}
                         (\i. ring_mul l (h(c i)) (ring_pow l ct i))) IN
                    {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
                    ring_sub l (ring_mul l g (ring_pow l u n)) ct IN
                    {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> ?b b1 x.
               b IN v /\ ring_inv k b IN v /\ ~(b = ring_0 k) /\ b1 IN v /\
               x IN v /\ ring_inv k x IN v /\ ~(x = ring_0 k) /\
               integral_element (subring_generated k s,k) I x /\
               ring_mul k (algebra_norm (k,l) h g) (ring_pow k b n) =
               ring_mul k (ring_add k g0 (ring_mul k p b1)) x`,
  let lemY1a = prove
   (`!l hg hp ze:B.
        hg IN ring_carrier l /\ hp IN ring_carrier l /\ ze IN ring_carrier l
        ==> ring_add l (ring_1 l)
              (ring_mul l (ring_sub l hg (ring_1 l))
                 (ring_add l (ring_1 l) (ring_mul l hp ze))) =
            ring_add l hg
              (ring_mul l hp (ring_mul l (ring_sub l hg (ring_1 l)) ze))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemY1b = prove
   (`!l hg hp zw:B.
        hg IN ring_carrier l /\ hp IN ring_carrier l /\ zw IN ring_carrier l
        ==> ring_add l (ring_1 l)
              (ring_mul l (ring_sub l hg (ring_1 l)) (ring_mul l hp zw)) =
            ring_add l (ring_1 l)
              (ring_mul l hp (ring_mul l (ring_sub l hg (ring_1 l)) zw))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemD1 = prove
   (`!l hg hp z zg:B.
        hg IN ring_carrier l /\ hp IN ring_carrier l /\
        z IN ring_carrier l /\ zg IN ring_carrier l
        ==> ring_sub l (ring_add l hg (ring_mul l hp z))
                       (ring_add l hg (ring_mul l hp zg)) =
            ring_mul l hp (ring_sub l z zg)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemD2 = prove
   (`!l hp z:B.
        hp IN ring_carrier l /\ z IN ring_carrier l
        ==> ring_sub l (ring_add l (ring_1 l) (ring_mul l hp z)) (ring_1 l) =
            ring_mul l hp z`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemX1 = prove
   (`!l g r y1 iy:B.
        g IN ring_carrier l /\ r IN ring_carrier l /\
        y1 IN ring_carrier l /\ iy IN ring_carrier l /\
        ring_mul l y1 iy = ring_1 l
        ==> ring_sub l (ring_mul l (ring_mul l g r) iy) (ring_1 l) =
            ring_mul l
             (ring_add l (ring_mul l g (ring_sub l r (ring_1 l)))
                         (ring_sub l g y1)) iy`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemX2 = prove
   (`!l g r un ct y1 iy:B.
        g IN ring_carrier l /\ r IN ring_carrier l /\
        un IN ring_carrier l /\ ct IN ring_carrier l /\
        y1 IN ring_carrier l /\ iy IN ring_carrier l /\
        ring_mul l y1 iy = ring_1 l
        ==> ring_sub l (ring_mul l (ring_mul l g r) iy) ct =
            ring_mul l
             (ring_add l
               (ring_add l (ring_mul l g (ring_sub l r un))
                           (ring_sub l (ring_mul l g un) ct))
               (ring_neg l (ring_mul l ct (ring_sub l y1 (ring_1 l))))) iy`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemX3 = prove
   (`!l yy y1 iy:B.
        yy IN ring_carrier l /\ y1 IN ring_carrier l /\
        iy IN ring_carrier l /\ ring_mul l y1 iy = ring_1 l
        ==> ring_mul l y1 (ring_mul l yy iy) = yy`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lab6 th = EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["sw"; "cw"; "hw"; "hpw"; "gw"; "guw"] (CONJUNCTS th)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "PN"; "P"; ""; "O1"; "S"; ""; "sv"; "PV"; ""; "";
    "G0"; "GU"; "KD"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c:A. c IN v ==> c IN ring_carrier k) /\
    (!c:A. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME `(v:A->bool) subring_of k`) THEN
      MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      MP_TAC(ASSUME `ring_homomorphism (k,l) (h:A->B)`) THEN
      MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ (g0:A) IN ring_carrier k /\
    (h:A->B) p IN ring_carrier l /\ h g0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> w subring_of l /\ (!z:B. z IN w ==> z IN ring_carrier l) /\
            (!c. c IN v ==> h c IN w) /\
            h p IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
            (g:B) IN w /\
            ~(g IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`
  (LABEL_TAC "PL") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [MP_TAC(ASSUME `valuation_subring l (w:B->bool)`) THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `(w:B->bool) subring_of l`) THEN
      MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC VALUATION_SUBRING_OVER_UNIFORMIZER_NONUNIT THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN ASM_REWRITE_TAC[];
      USE_THEN "GU" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      USE_THEN "GU" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                 `w1:B->bool`] VALUATION_SUBRING_SPLIT_PLACE_IDEMPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `ze:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1" o SYM)))
   (LABEL_TAC "e2")))) THEN
  USE_THEN "PL" (MP_TAC o SPEC `w1:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["s1"; "c1"; "h1"; "hp1"; "g1"; "gu1"] (CONJUNCTS th))) THEN
  ABBREV_TAC
   `y1 = ring_add l (ring_1 l)
           (ring_mul l (ring_sub l ((h:A->B) g0) (ring_1 l)) e)` THEN
  SUBGOAL_THEN `(y1:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "y1" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN w1 /\
        (y1:B) = ring_add l ((h:A->B) g0) (ring_mul l (h p) z)`
  (LABEL_TAC "Y1a") THENL
   [EXISTS_TAC `ring_mul l (ring_sub l ((h:A->B) g0) (ring_1 l)) ze` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[IN_SUBRING_1];
      EXPAND_TAC "y1" THEN USE_THEN "e1" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC lemY1a THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v)) /\
        ~(w = w1)
        ==> ?z. z IN w /\
                (y1:B) = ring_add l (ring_1 l) (ring_mul l (h p) z)`
  (LABEL_TAC "Y1b") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    USE_THEN "PL" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "e2" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `zw:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ew"))) THEN
    EXISTS_TAC `ring_mul l (ring_sub l ((h:A->B) g0) (ring_1 l)) zw` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[IN_SUBRING_1];
      EXPAND_TAC "y1" THEN USE_THEN "ew" SUBST1_TAC THEN
      MATCH_MP_TAC lemY1b THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                 `w1:B->bool`; `g0:A`; `y1:B`]
    VALUATION_SUBRING_NORM_SPLIT_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "n1"))) THEN
  REMOVE_THEN "KD" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:(B->bool)->B` (X_CHOOSE_THEN
   `ctt:(B->bool)->B` (X_CHOOSE_THEN `mm:(B->bool)->num` (X_CHOOSE_THEN
     `cc:(B->bool)->num->A` (LABEL_TAC "KS"))))) THEN
  ABBREV_TAC
   `W = {w:B->bool | valuation_subring l w /\
                     !c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v)}`
  THEN
  SUBGOAL_THEN
   `!w:B->bool. w IN W <=>
                valuation_subring l w /\
                !c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v)`
  (LABEL_TAC "Wdef") THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(W:(B->bool)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`]
      VALUATION_SUBRING_FUNDAMENTAL_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `W:(B->bool)->bool`; `\w:B->bool. w`;
    `\w:B->bool. {x:B | x IN w /\ (x = ring_0 l \/ ~(ring_inv l x IN w))}`;
    `\w:B->bool. if w = w1 then ring_1 l else (uu:(B->bool)->B) w`]
   VALUATION_SUBRINGS_APPROXIMATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
      MAP_EVERY X_GEN_TAC [`w:B->bool`; `w':B->bool`] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC VALUATION_SUBRING_EXTENSIONS_INCOMPARABLE THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
       [USE_THEN "PL" (MP_TAC o SPEC `w:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_SUBRING_1]];
        USE_THEN "KS" (MP_TAC o SPEC `w:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "AP"))) THEN
  SUBGOAL_THEN
   `!w. valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> (rho:B) IN w /\
            ~(rho IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}) /\
            (y1:B) IN w /\
            ~(y1 IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`
  (LABEL_TAC "RY") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    USE_THEN "PL" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN lab6] THEN
    USE_THEN "AP" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rw")) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
      VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "m1" (el 3 (CONJUNCTS th)) THEN
      LABEL_TAC "mmur" (el 7 (CONJUNCTS th))) THEN
    ASM_CASES_TAC `w:B->bool = w1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REMOVE_THEN "rw" (LABEL_TAC "rw" o REWRITE_RULE[]) THEN
      USE_THEN "Y1a" (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (fun yz ->
      USE_THEN "G0" (X_CHOOSE_THEN `zg:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (fun gz ->
        SUBGOAL_THEN `(y1:B) IN w1` ASSUME_TAC THENL
         [SUBST1_TAC yz THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
          ASM_SIMP_TAC[IN_SUBRING_MUL];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC VALUATION_SUBRING_CONGRUENT_UNIT THEN
          EXISTS_TAC `ring_1 l:B` THEN ASM_SIMP_TAC[IN_SUBRING_1];
          MATCH_MP_TAC VALUATION_SUBRING_CONGRUENT_UNIT THEN
          EXISTS_TAC `g:B` THEN ASM_REWRITE_TAC[] THEN
          GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [yz] THEN
          GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [gz] THEN
          MP_TAC(ISPECL [`l:B ring`; `(h:A->B) g0`; `(h:A->B) p`; `z:B`;
                         `zg:B`] lemD1) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          USE_THEN "mmur" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[IN_SUBRING_SUB]]))))));
      ALL_TAC] THEN
    REMOVE_THEN "rw" (fun th -> LABEL_TAC "rw"
     (REWRITE_RULE[ASSUME `~(w:B->bool = w1)`] th)) THEN
    USE_THEN "KS" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                         ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    USE_THEN "Y1b" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (fun yz ->
      SUBGOAL_THEN `(y1:B) IN w` ASSUME_TAC THENL
       [SUBST1_TAC yz THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
        ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_1];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC VALUATION_SUBRING_CONGRUENT_UNIT THEN
        EXISTS_TAC `(uu:(B->bool)->B) w` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC VALUATION_SUBRING_CONGRUENT_UNIT THEN
        EXISTS_TAC `ring_1 l:B` THEN ASM_SIMP_TAC[IN_SUBRING_1] THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [yz] THEN
        MP_TAC(ISPECL [`l:B ring`; `(h:A->B) p`; `z:B`] lemD2) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "mmur" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]])));
    ALL_TAC] THEN
  USE_THEN "RY" (MP_TAC o SPEC `w1:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["r1"; "ru1"; "y11"; "yu1"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(y1:B = ring_0 l) /\ ~(rho:B = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "yu1" (MP_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    USE_THEN "ru1" (MP_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    USE_THEN "y11" MP_TAC THEN USE_THEN "r1" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `iy = ring_inv l (y1:B)` THEN
  SUBGOAL_THEN `(iy:B) IN ring_carrier l /\ ring_mul l y1 iy = ring_1 l`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yi")) THENL
   [EXPAND_TAC "iy" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC `rn = ring_pow l (rho:B) n` THEN
  SUBGOAL_THEN `(rn:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "rn" THEN MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `x3 = ring_mul l (ring_mul l g rn) (iy:B)` THEN
  SUBGOAL_THEN `(x3:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "x3" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> (rn:B) IN w /\ (iy:B) IN w /\ (x3:B) IN w /\
            ~(x3 IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`
  (LABEL_TAC "XU3") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    USE_THEN "PL" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN lab6] THEN
    USE_THEN "RY" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> EVERY(map2 (fun n c -> LABEL_TAC n c)
     ["rw"; "ruw"; "yw"; "yuw"] (CONJUNCTS th))) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
      VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "m1" (el 3 (CONJUNCTS th)) THEN
      LABEL_TAC "mmul" (el 6 (CONJUNCTS th))) THEN
    SUBGOAL_THEN
     `(rn:B) IN w /\
      ~(rn IN {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "rn" THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC VALUATION_SUBRING_NONUNITS_PRIME_POW THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(iy:B) IN w /\
      ~(iy IN {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [EXPAND_TAC "iy" THEN USE_THEN "yuw" MP_TAC THEN
        USE_THEN "yw" MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        MESON_TAC[];
        DISCH_TAC THEN DISCH_TAC THEN USE_THEN "m1" MP_TAC THEN
        REWRITE_TAC[] THEN USE_THEN "yi" (SUBST1_TAC o SYM) THEN
        USE_THEN "mmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "x3" THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
      MATCH_MP_TAC VALUATION_SUBRING_NONUNITS_PRIME THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
      MATCH_MP_TAC VALUATION_SUBRING_NONUNITS_PRIME THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (x3:B) (ring_1 l) IN
    {z | z IN w1 /\ (z = ring_0 l \/ ~(ring_inv l z IN w1))}`
  (LABEL_TAC "x31") THENL
   [MP_TAC(ISPECL [`l:B ring`; `w1:B->bool`]
      VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "madd" (el 5 (CONJUNCTS th)) THEN
      LABEL_TAC "mmul" (el 6 (CONJUNCTS th)) THEN
      LABEL_TAC "mmur" (el 7 (CONJUNCTS th))) THEN
    USE_THEN "XU3" (MP_TAC o SPEC `w1:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "AP" (MP_TAC o SPEC `w1:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`l:B ring`; `w1:B->bool`; `rho:B`; `ring_1 l:B`; `n:num`]
      VALUATION_SUBRING_POW_CONGRUENT) THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_POW_ONE] THEN DISCH_TAC THEN
    EXPAND_TAC "x3" THEN
    MP_TAC(ISPECL [`l:B ring`; `g:B`; `rn:B`; `y1:B`; `iy:B`] lemX1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mmur" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "madd" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "mmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "Y1a" (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (fun yz ->
    USE_THEN "G0" (X_CHOOSE_THEN `zg:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (fun gz ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [gz] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [yz] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) g0`; `(h:A->B) p`; `zg:B`;
                     `z:B`] lemD1) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "mmur" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB]))))));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `rho:B`]
    VALUATION_SUBRING_UNIT_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_THEN(fun th -> USE_THEN "RY" (fun ry -> MP_TAC(MATCH_MP ry th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                 `s:A->bool`; `w1:B->bool`; `x3:B`]
    VALUATION_SUBRING_NORM_UNIT_RESIDUES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_THEN(fun th ->
        USE_THEN "XU3" (fun xu -> MP_TAC(MATCH_MP xu th))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    USE_THEN "PL" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN lab6] THEN
    USE_THEN "KS" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "RY" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "XU3" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "AP" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC
     (REWRITE_RULE[ASSUME `~(w:B->bool = w1)`] (CONJUNCT2 th))) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
      VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "mneg" (el 4 (CONJUNCTS th)) THEN
      LABEL_TAC "madd" (el 5 (CONJUNCTS th)) THEN
      LABEL_TAC "mmul" (el 6 (CONJUNCTS th)) THEN
      LABEL_TAC "mmur" (el 7 (CONJUNCTS th))) THEN
    MAP_EVERY EXISTS_TAC
     [`(ctt:(B->bool)->B) w`; `(mm:(B->bool)->num) w`;
      `(cc:(B->bool)->num->A) w`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "x3" THEN
    MP_TAC(ISPECL
     [`l:B ring`; `g:B`; `rn:B`; `ring_pow l ((uu:(B->bool)->B) w) n`;
      `(ctt:(B->bool)->B) w`; `y1:B`; `iy:B`] lemX2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mmur" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "madd" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "madd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "mmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "rn" THEN MATCH_MP_TAC VALUATION_SUBRING_POW_CONGRUENT THEN
      ASM_REWRITE_TAC[];
      USE_THEN "mneg" MATCH_MP_TAC THEN USE_THEN "mmul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "Y1b" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (fun yz ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [yz] THEN
        MP_TAC(ISPECL [`l:B ring`; `(h:A->B) p`; `z:B`] lemD2) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "mmur" MATCH_MP_TAC THEN ASM_REWRITE_TAC[])))];
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`algebra_norm (k,l) (h:A->B) rho`; `b1:A`;
    `algebra_norm (k,l) (h:A->B) x3`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul l y1 (x3:B) = ring_mul l g rn` (LABEL_TAC "yx")
  THENL
   [EXPAND_TAC "x3" THEN MATCH_MP_TAC lemX3 THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `rho:B`; `n:num`]
    ALGEBRA_NORM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `g:B`; `rn:B`]
    ALGEBRA_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "yx" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y1:B`; `x3:B`]
    ALGEBRA_NORM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "n1" (fun th -> REWRITE_TAC[th]));;

the_interface := mg_valnorm_residues_saved_interface;;
type_invention_error := mg_valnorm_residues_saved_tie;;
