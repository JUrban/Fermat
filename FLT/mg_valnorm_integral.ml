(* ========================================================================= *)
(* Integrality tested at the valuation rings over a discrete valuation ring, *)
(* and the norm of an element with integral residues.                        *)
(*                                                                           *)
(* Let h : k -> l be a finite extension of fields, v a valuation subring of  *)
(* k that is a DVR with a generator p of its maximal ideal, B the integral   *)
(* closure of v in l (assumed finite over v), and s a subring of v that      *)
(* holds p v (s = r0 + p v for a subring r0 of v: the elements of v whose    *)
(* residue lies in the residue ring of r0).                                  *)
(*                                                                           *)
(* VALUATION_SUBRING_INTEGRAL_RESIDUES: an element x of B that satisfies, at *)
(* every valuation subring w of l over v, a monic relation with coefficients *)
(* in h(s) modulo the maximal ideal of w, is integral over s. (Integrality   *)
(* over s is tested on the residues at the places over v.)                   *)
(* VALUATION_SUBRING_NORM_INTEGRAL_RESIDUES: the trace and the norm of such  *)
(* an x are integral over s. For l = k the norm of x is x and the statement  *)
(* is direct (VALUATION_SUBRING_NORM_INTEGRAL_RESIDUES_SELF).                *)
(*                                                                           *)
(* The proof. Let C be the integral closure of s in l. (1) h(p) B lies in C  *)
(* (INTEGRAL_ELEMENT_SCALE_SUBRING: a monic relation of z over v, scaled by  *)
(* p, is a relation of h(p) z over p v). (2) The elements of l that are      *)
(* nonunits of every w lie in C: a power of such an element lies in h(p) B   *)
(* (VALUATION_SUBRING_OVER_RADICAL_INTEGRAL). (3) By the approximation       *)
(* theorem there is for each w an element e_w that is 1 modulo the maximal   *)
(* ideal of w and a nonunit at the other places; e_w^2 - e_w is a nonunit    *)
(* everywhere, so e_w lies in C. (4) If x^n + sum c_i x^i is a nonunit of w, *)
(* then e_w^n times it is a nonunit everywhere, and it is a monic relation   *)
(* of e_w x with coefficients c_i e_w^(n-i) in C: e_w x lies in C            *)
(* (INTEGRAL_ELEMENT_SCALED_RELATION). (5) x minus the sum of the e_w x is a *)
(* nonunit everywhere.                                                       *)
(*                                                                           *)
(* Two general lemmas on relations go with it: a relation modulo an ideal    *)
(* depends only on the class of x (RING_MONIC_RELATION_CONGRUENT, and for    *)
(* the maximal ideal of a valuation subring                                  *)
(* VALUATION_SUBRING_MONIC_RELATION_CONGRUENT), and a polynomial relation    *)
(* with a unit coefficient over a valuation subring below gives a monic one  *)
(* (VALUATION_SUBRING_RESIDUE_MONIC_RELATION).                               *)
(*                                                                           *)
(* The maximal ideal of a valuation subring w of l is written in place, as   *)
(* FLT/valuation_finite.ml does: {x | x IN w /\ (x = ring_0 l \/             *)
(* ~(ring_inv l x IN w))}. The texts are read under prioritize_num with      *)
(* type_invention_error on; the interface is restored at the end.            *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

let mg_valnorm_integral_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_valnorm_split.ml";;
type_invention_error := mg_valnorm_integral_saved_tie;;

let mg_valnorm_integral_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Monic relations with a value in the base ring.                            *)
(* ------------------------------------------------------------------------- *)

(* x^n + sum_{i<n} h(c_i) x^i = h(d) with n > 0 makes x integral.            *)
let INTEGRAL_ELEMENT_FROM_RELATION_VALUE = prove
 (`!(r:A ring) (r':B ring) h x n c d.
        ring_homomorphism(r,r') h /\ x IN ring_carrier r' /\ ~(n = 0) /\
        (!i. i < n ==> c i IN ring_carrier r) /\ d IN ring_carrier r /\
        ring_add r' (ring_pow r' x n)
          (ring_sum r' {i | i < n}
             (\i. ring_mul r' (h(c i)) (ring_pow r' x i))) = h d
        ==> integral_element (r,r') h x`,
  let lemma1 = prove
   (`!r' a s e:B.
        a IN ring_carrier r' /\ s IN ring_carrier r' /\
        e IN ring_carrier r' /\ ring_add r' a s = e
        ==> ring_add r' a (ring_sub r' s e) = ring_0 r'`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; "C"; ""; "rel"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(h:A->B) d IN ring_carrier r' /\ (c:num->A) 0 IN ring_carrier r /\
    (h:A->B) (c 0) IN ring_carrier r' /\
    (!i. i < n ==> (h:A->B) (c i) IN ring_carrier r')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; LT_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\i. if i = 0 then ring_sub r ((c:num->A) 0) d else c i`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r' {i | i < n}
      (\i. ring_mul r'
             ((h:A->B) (if i = 0 then ring_sub r (c 0) d else c i))
             (ring_pow r' x i)) =
    ring_sub r'
      (ring_sum r' {i | i < n}
         (\i. ring_mul r' (h(c i)) (ring_pow r' x i))) (h d)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[RING_POW; RING_SUM]] THEN
  MP_TAC(ISPECL
   [`r':B ring`; `\i:num. ring_mul r' ((h:A->B)(c i)) (ring_pow r' x i)`;
    `\i:num. if i = 0 then (h:A->B) d else ring_0 r'`; `{i:num | i < n}`]
   RING_SUM_SUB) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[LT_NZ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[ring_pow] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_SUB];
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_MUL; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Scaled relations.                                                         *)
(* ------------------------------------------------------------------------- *)

(* If u^n (x^n + sum_{i<n} c_i x^i) and the c_i u^(n-i) lie in a subring d   *)
(* of l, then u x is integral over d.                                        *)
let INTEGRAL_ELEMENT_SCALED_RELATION = prove
 (`!(l:B ring) d u x n c.
        d subring_of l /\ u IN ring_carrier l /\ x IN ring_carrier l /\
        ~(n = 0) /\
        (!i. i < n
             ==> c i IN ring_carrier l /\
                 ring_mul l (c i) (ring_pow l u (n - i)) IN d) /\
        ring_mul l (ring_pow l u n)
          (ring_add l (ring_pow l x n)
             (ring_sum l {i | i < n}
                (\i. ring_mul l (c i) (ring_pow l x i)))) IN d
        ==> integral_element (subring_generated l d,l) I (ring_mul l u x)`,
  let lemma1 = prove
   (`!l a b e:B.
        a IN ring_carrier l /\ b IN ring_carrier l /\ e IN ring_carrier l
        ==> ring_mul l (ring_mul l a b) e = ring_mul l a (ring_mul l e b)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; "C"; "val"] (CONJUNCTS th))) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION_VALUE THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\i. ring_mul l ((c:num->B) i) (ring_pow l u (n - i))`;
    `ring_mul l (ring_pow l u n)
      (ring_add l (ring_pow l x n)
         (ring_sum l {i | i < n}
            (\i. ring_mul l ((c:num->B) i) (ring_pow l x i))))`] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_MUL; I_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `u:B`; `x:B`; `ring_1 l:B`; `c:num->B`; `n:num`]
    INTEGRAL_HOMOGENEOUS_SCALE) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_POW_ONE; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[RING_POW; RING_MUL]);;

(* If p v lies in the subring s of k, then h(p) z is integral over s for     *)
(* every z integral over the subring v: a relation of z over v, scaled by p. *)
let INTEGRAL_ELEMENT_SCALE_SUBRING = prove
 (`!(h:A->B) k l v s p z.
        ring_homomorphism(k,l) h /\ v subring_of k /\ s subring_of k /\
        p IN v /\ (!b. b IN v ==> ring_mul k p b IN s) /\
        integral_element (subring_generated k v,l) h z
        ==> integral_element (subring_generated k s,l) h
              (ring_mul l (h p) z)`,
  let lemma1 = prove
   (`!l a b e:B.
        a IN ring_carrier l /\ b IN ring_carrier l /\ e IN ring_carrier l
        ==> ring_mul l a (ring_mul l b e) = ring_mul l b (ring_mul l a e)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   ["hh"; ""; ""; ""; "PV"; "iz"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!x:A. x IN v ==> x IN ring_carrier k) /\
    (!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier k /\ (h:A->B) p IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated k (v:A->bool),l) (h:A->B) /\
    ring_homomorphism (subring_generated k (s:A->bool),l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `h:A->B`;
                 `z:B`] INTEGRAL_ELEMENT_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `c:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "cv") (LABEL_TAC "rel")))))) THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SCALED_RELATION THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `\i:num. (h:A->B) (c i)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `0 < n` THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(c:num->A) i IN v /\ c i IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?j. n - i = SUC j` (X_CHOOSE_THEN `j:num` SUBST1_TAC)
    THENL
     [EXISTS_TAC `n - i - 1` THEN UNDISCH_TAC `i < (n:num)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_pow] THEN
    SUBGOAL_THEN
     `ring_pow k (p:A) j IN ring_carrier k /\
      ring_mul k (c (i:num)) (ring_pow k p j) IN ring_carrier k /\
      ring_mul k (c i) (ring_pow k p j) IN v`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; IN_SUBRING_MUL; IN_SUBRING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) (c (i:num)))
                 (ring_mul l (h p) (ring_pow l (h p) j)) =
      h (ring_mul k p (ring_mul k (c i) (ring_pow k p j)))`
    SUBST1_TAC THENL
     [USE_THEN "hh" (fun th -> ASM_SIMP_TAC
       [MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
      MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_0 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A monic relation modulo an ideal depends only on the class of x.          *)
(* ------------------------------------------------------------------------- *)

let RING_MONIC_RELATION_CONGRUENT = prove
 (`!(l:B ring) w m x y n c.
        w subring_of l /\ ring_ideal (subring_generated l w) m /\
        x IN w /\ y IN w /\ ring_sub l x y IN m /\
        (!i. i < n ==> c i IN w)
        ==> ring_sub l
              (ring_add l (ring_pow l x n)
                 (ring_sum l {i | i < n}
                    (\i. ring_mul l (c i) (ring_pow l x i))))
              (ring_add l (ring_pow l y n)
                 (ring_sum l {i | i < n}
                    (\i. ring_mul l (c i) (ring_pow l y i)))) IN m`,
  let lemma1 = prove
   (`!l x xa y ya:B.
        x IN ring_carrier l /\ xa IN ring_carrier l /\
        y IN ring_carrier l /\ ya IN ring_carrier l
        ==> ring_sub l (ring_mul l x xa) (ring_mul l y ya) =
            ring_add l (ring_mul l x (ring_sub l xa ya))
                       (ring_mul l ya (ring_sub l x y))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!l a xa ya:B.
        a IN ring_carrier l /\ xa IN ring_carrier l /\ ya IN ring_carrier l
        ==> ring_mul l a xa =
            ring_add l (ring_mul l a ya) (ring_mul l a (ring_sub l xa ya))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma3 = prove
   (`!l xa ya sa da:B.
        xa IN ring_carrier l /\ ya IN ring_carrier l /\
        sa IN ring_carrier l /\ da IN ring_carrier l
        ==> ring_sub l (ring_add l xa (ring_add l sa da)) (ring_add l ya sa) =
            ring_add l (ring_sub l xa ya) da`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; "idl"; ""; ""; ""; "C"] (CONJUNCTS th))) THEN
  USE_THEN "idl" (MP_TAC o GEN_REWRITE_RULE I [ring_ideal]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; "m0"; ""; "madd"; "mmul"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l /\
    (!i. i < n ==> (c:num->B) i IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_sub l (ring_pow l (x:B) i) (ring_pow l y i) IN m`
  (LABEL_TAC "pw") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `x:B`; `ring_pow l (x:B) i`; `y:B`;
                   `ring_pow l (y:B) i`] lemma1) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "madd" MATCH_MP_TAC THEN CONJ_TAC THEN
    USE_THEN "mmul" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l {i | i < n} (\i. ring_mul l ((c:num->B) i) (ring_pow l x i)) =
    ring_add l
     (ring_sum l {i | i < n} (\i. ring_mul l (c i) (ring_pow l y i)))
     (ring_sum l {i | i < n}
        (\i. ring_mul l (c i)
               (ring_sub l (ring_pow l x i) (ring_pow l y i))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `\i:num. ring_mul l ((c:num->B) i) (ring_pow l y i)`;
      `\i:num. ring_mul l ((c:num->B) i)
                 (ring_sub l (ring_pow l x i) (ring_pow l y i))`;
      `{i:num | i < n}`] RING_SUM_ADD) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC lemma2 THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ring_pow l (x:B) n`; `ring_pow l (y:B) n`;
    `ring_sum l {i | i < n} (\i. ring_mul l ((c:num->B) i) (ring_pow l y i))`;
    `ring_sum l {i | i < n}
       (\i. ring_mul l ((c:num->B) i)
              (ring_sub l (ring_pow l x i) (ring_pow l y i)))`] lemma3) THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "madd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`l:B ring`; `\z:B. z IN m`] RING_SUM_CLOSED)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "madd" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "mmul" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* The same for the maximal ideal of a valuation subring w of l: if x = y    *)
(* modulo the nonunits and y satisfies a relation over w modulo the          *)
(* nonunits, then x satisfies it.                                            *)
let VALUATION_SUBRING_MONIC_RELATION_CONGRUENT = prove
 (`!(l:B ring) w x y n c.
        valuation_subring l w /\ x IN w /\ y IN w /\
        ring_sub l x y IN
        {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
        (!i. i < n ==> c i IN w) /\
        ring_add l (ring_pow l y n)
          (ring_sum l {i | i < n}
             (\i. ring_mul l (c i) (ring_pow l y i))) IN
        {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
        ==> ring_add l (ring_pow l x n)
              (ring_sum l {i | i < n}
                 (\i. ring_mul l (c i) (ring_pow l x i))) IN
            {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`,
  let lemma1 = prove
   (`!l a b:B.
        a IN ring_carrier l /\ b IN ring_carrier l
        ==> ring_add l b (ring_sub l a b) = a`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and rx =
   `ring_add l (ring_pow l (x:B) n)
      (ring_sum l {i | i < n} (\i. ring_mul l (c i) (ring_pow l x i)))`
  and ry =
   `ring_add l (ring_pow l (y:B) n)
      (ring_sum l {i | i < n} (\i. ring_mul l (c i) (ring_pow l y i)))` in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l (w:B->bool)) m`
  (LABEL_TAC "idl") THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`; `x:B`; `y:B`;
                 `n:num`; `c:num->B`] RING_MONIC_RELATION_CONGRUENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "idl" (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_ideal]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL
   [ry; mk_comb(mk_comb(`ring_sub (l:B ring)`,rx),ry)]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM]);;

(* The closure rules of the nonunits of a valuation subring, in place (the   *)
(* instance of VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES of                    *)
(* FLT/valuationext.ml at the set of nonunits).                              *)
let VALUATION_SUBRING_NONUNITS_CLAUSES = prove
 (`!(l:B ring) w.
        valuation_subring l w
        ==> w subring_of l /\
            (!a. a IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
                 ==> a IN w) /\
            ring_0 l IN
            {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
            ~(ring_1 l IN
              {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}) /\
            (!a. a IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
                 ==> ring_neg l a IN
                     {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}) /\
            (!a b. a IN
                   {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
                   b IN
                   {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
                   ==> ring_add l a b IN
                       {z | z IN w /\
                            (z = ring_0 l \/ ~(ring_inv l z IN w))}) /\
            (!a b. a IN w /\
                   b IN
                   {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
                   ==> ring_mul l a b IN
                       {z | z IN w /\
                            (z = ring_0 l \/ ~(ring_inv l z IN w))}) /\
            (!a b. a IN
                   {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
                   b IN w
                   ==> ring_mul l a b IN
                       {z | z IN w /\
                            (z = ring_0 l \/ ~(ring_inv l z IN w))})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->bool`;
    `{z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`]
   VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
  ABBREV_TAC
   `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}` THEN
  REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_neg l (a:B) = ring_sub l (ring_0 l) a` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_LZERO THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The elements that are nonunits of every valuation subring over v are      *)
(* integral over every subring s of k that holds p v.                        *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_OVER_RADICAL_INTEGRAL = prove
 (`!(h:A->B) k l v p s y.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h /\
        p IN v /\ ~(ring_inv k p IN v) /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        s subring_of k /\ (!b. b IN v ==> ring_mul k p b IN s) /\
        y IN ring_carrier l /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
             ==> y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w)))
        ==> integral_element (subring_generated k s,l) h y`,
  let lemma1 = prove
   (`!l y hp z R:B.
        y IN ring_carrier l /\ hp IN ring_carrier l /\
        z IN ring_carrier l /\ R IN ring_carrier l
        ==> ring_mul l y (ring_mul l (ring_mul l hp z) R) =
            ring_mul l hp (ring_mul l z (ring_mul l y R))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "PN"; "P"; ""; "PV"; ""; "Y"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ ~(p = ring_0 k) /\
    (h:A->B) p IN ring_carrier l /\
    ring_homomorphism (subring_generated k (s:A->bool),l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_INV_0; IN_SUBRING_0];
      ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]];
    ALL_TAC] THEN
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
  SUBGOAL_THEN
   `!w:B->bool.
        w IN W
        ==> ?N z. ~(N = 0) /\ z IN w /\
                  ring_pow l y N = ring_mul l ((h:A->B) p) z`
  MP_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN
    USE_THEN "Wdef" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_OVER_NONUNIT_POWER THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "Y" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `NN:(B->bool)->num`
   (X_CHOOSE_THEN `zf:(B->bool)->B` (LABEL_TAC "NN"))) THEN
  SUBGOAL_THEN
   `!w:B->bool.
        valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> ?z. z IN w /\
                ring_pow l y (SUC(nsum (W:(B->bool)->bool) NN)) =
                ring_mul l (h p) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) IN W /\ w subring_of l /\ (y:B) IN w`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "Wdef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
      USE_THEN "Y" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "NN" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `z2 = (zf:(B->bool)->B) w` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`NN:(B->bool)->num`; `W:(B->bool)->bool`; `w:B->bool`]
      NSUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
    ABBREV_TAC `R = ring_pow l (y:B) (nsum (W DELETE (w:B->bool)) NN)` THEN
    SUBGOAL_THEN
     `(R:B) IN w /\ R IN ring_carrier l /\ (z2:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN
      ASM_SMT_TAC[IN_SUBRING_POW; SUBRING_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l z2 (ring_mul l y R):B` THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                 `ring_pow l (y:B) (SUC(nsum (W:(B->bool)->bool) NN))`]
    VALUATION_SUBRING_OVER_DIVIDE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `s:A->bool`;
                 `p:A`; `z:B`] INTEGRAL_ELEMENT_SCALE_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`SUC(nsum (W:(B->bool)->bool) NN)`; `ring_mul l ((h:A->B) p) z`] THEN
  ASM_REWRITE_TAC[NOT_SUC; I_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING;
                 IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* An element that is 1 modulo the nonunits of one valuation subring w1 over *)
(* v and a nonunit of the others, integral over s.                           *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_OVER_IDEMPOTENT_INTEGRAL = prove
 (`!(h:A->B) k l v p s w1.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h /\
        p IN v /\ ~(ring_inv k p IN v) /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        s subring_of k /\ (!b. b IN v ==> ring_mul k p b IN s) /\
        valuation_subring l w1 /\
        (!c. c IN ring_carrier k ==> (h c IN w1 <=> c IN v))
        ==> ?e. integral_element (subring_generated k s,l) h e /\
                (!w. valuation_subring l w /\
                     (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
                     ==> e IN w) /\
                ring_sub l e (ring_1 l) IN
                {x | x IN w1 /\ (x = ring_0 l \/ ~(ring_inv l x IN w1))} /\
                (!w. valuation_subring l w /\
                     (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v)) /\
                     ~(w = w1)
                     ==> e IN w /\ (e = ring_0 l \/ ~(ring_inv l e IN w)))`,
  let lemE1 = prove
   (`!l e:B.
        e IN ring_carrier l
        ==> ring_sub l (ring_mul l e e) e =
            ring_mul l e (ring_sub l e (ring_1 l))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemE2 = prove
   (`!l e:B.
        e IN ring_carrier l
        ==> ring_sub l (ring_mul l e e) e =
            ring_mul l (ring_sub l e (ring_1 l)) e`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemE3 = prove
   (`!l e:B.
        e IN ring_carrier l
        ==> ring_add l (ring_mul l e e)
              (ring_add l (ring_mul l (ring_0 l) (ring_1 l))
                          (ring_mul l (ring_neg l (ring_1 l)) e)) =
            ring_sub l (ring_mul l e e) e`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "PN"; "P"; ""; "PV"; ""; "O1"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated k (s:A->bool),l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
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
    `\w:B->bool. if w = w1 then ring_1 l else ring_0 l:B`]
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
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[valuation_subring; IN_SUBRING_0; IN_SUBRING_1]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "AP"))) THEN
  SUBGOAL_THEN
   `!w:B->bool.
        valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> w subring_of l /\ e IN w /\
            ring_sub l e (if w = w1 then ring_1 l else ring_0 l) IN
            {x | x IN w /\ (x = ring_0 l \/ ~(ring_inv l x IN w))} /\
            ring_ideal (subring_generated l w)
             {x:B | x IN w /\ (x = ring_0 l \/ ~(ring_inv l x IN w))}`
  (LABEL_TAC "AQ") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    USE_THEN "AP" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  EXISTS_TAC `e:B` THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    USE_THEN "AQ" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    USE_THEN "AQ" (MP_TAC o SPEC `w1:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    USE_THEN "AQ" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    SIMP_TAC[ASSUME `~(w:B->bool = w1)`; ASSUME `(e:B) IN ring_carrier l`;
             RING_SUB_RZERO; IN_ELIM_THM]] THEN
  SUBGOAL_THEN
   `integral_element (subring_generated k (s:A->bool),l) (h:A->B)
      (ring_sub l (ring_mul l e e) e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_OVER_RADICAL_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `p:A`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l e e) e IN
      {x:B | x IN w /\ (x = ring_0 l \/ ~(ring_inv l x IN w))}`
    MP_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
    USE_THEN "AQ" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ea") (LABEL_TAC "idl")))) THEN
    USE_THEN "idl" (MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [ring_ideal]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(LABEL_TAC "mmul") THEN
    ASM_CASES_TAC `w:B->bool = w1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `e:B`] lemE1) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "mmul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REMOVE_THEN "ea" MP_TAC THEN REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `e:B`] lemE2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "mmul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_1] THEN
      REMOVE_THEN "ea" MP_TAC THEN
      SIMP_TAC[ASSUME `~(w:B->bool = w1)`; ASSUME `(e:B) IN ring_carrier l`;
               RING_SUB_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (subring_generated k (s:A->bool),l) (h:A->B) x}
    subring_of l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION_VALUE THEN
  MAP_EVERY EXISTS_TAC
   [`2`; `\i:num. if i = 0 then ring_0 l else ring_neg l (ring_1 l):B`;
    `ring_sub l (ring_mul l e e) (e:B)`] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM; ARITH_EQ;
               IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_0; INTEGRAL_ELEMENT_NEG;
                 INTEGRAL_ELEMENT_1];
    MP_TAC(ISPECL
     [`l:B ring`;
      `\i:num. ring_mul l (if i = 0 then ring_0 l else ring_neg l (ring_1 l))
                          (ring_pow l (e:B) i)`] RING_SUM_LT_2) THEN
    ASM_SIMP_TAC[RING_POW_1; ARITH_EQ; ring_pow; RING_MUL; RING_0; RING_1;
                 RING_NEG] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[RING_POW_2] THEN
    MATCH_MP_TAC lemE3 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality over s tested on the residues at the valuation subrings over  *)
(* v.                                                                        *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_INTEGRAL_RESIDUES = prove
 (`!(h:A->B) k l v p s x.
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
        integral_element (subring_generated k v,l) h x /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
             ==> ?n c. (!i. i < n ==> c i IN s) /\
                       ring_add l (ring_pow l x n)
                         (ring_sum l {i | i < n}
                            (\i. ring_mul l (h(c i)) (ring_pow l x i))) IN
                       {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> integral_element (subring_generated k s,l) h x`,
  let lemma2 = prove
   (`!l x e t:B.
        x IN ring_carrier l /\ e IN ring_carrier l /\ t IN ring_carrier l
        ==> ring_sub l x t =
            ring_neg l
             (ring_add l (ring_mul l x (ring_sub l e (ring_1 l)))
                         (ring_sub l t (ring_mul l e x)))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma3 = prove
   (`!l x t:B.
        x IN ring_carrier l /\ t IN ring_carrier l
        ==> ring_add l (ring_sub l x t) t = x`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lab8 th = EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["ws"; "mw"; "m0"; "m1"; "mneg"; "madd"; "mmul"; "mmur"] (CONJUNCTS th))
  and lab4 th = EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["e1"; "e2"; "e3"; "e4"] (CONJUNCTS th)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "PN"; "P"; ""; "sv"; "PV"; "ix"; "REL"]
   (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated k (s:A->bool),l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
  REMOVE_THEN "ix" MP_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_INTEGRAL_EXTENSIONS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xw")) THEN
  ABBREV_TAC
   `IC = {y | integral_element (subring_generated k (s:A->bool),l)
                               (h:A->B) y}` THEN
  SUBGOAL_THEN `(x:B) IN IC` MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "IC" THEN REWRITE_TAC[IN_ELIM_THM]] THEN
  SUBGOAL_THEN `(IC:B->bool) subring_of l` (LABEL_TAC "ICs") THENL
   [EXPAND_TAC "IC" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN s ==> (h:A->B) a IN IC` (LABEL_TAC "ICh") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXPAND_TAC "IC" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. integral_element (subring_generated l IC,l) I y ==> y IN IC`
  (LABEL_TAC "idem") THENL
   [X_GEN_TAC `y:B` THEN EXPAND_TAC "IC" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l /\
          (!w. valuation_subring l w /\
               (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
               ==> y IN {z | z IN w /\
                             (z = ring_0 l \/ ~(ring_inv l z IN w))})
          ==> y IN IC`
  (LABEL_TAC "rad") THENL
   [X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM])) THEN
    EXPAND_TAC "IC" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC VALUATION_SUBRING_OVER_RADICAL_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `p:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN s
          ==> a IN ring_carrier k /\ a IN v /\ (h:A->B) a IN ring_carrier l`
  (LABEL_TAC "sk") THENL
   [USE_THEN "sv" (fun sv -> SMT_TAC
     [sv; SUBSET; SUBRING_OF_IMP_SUBSET; RING_HOMOMORPHISM_IN_CARRIER;
      ASSUME `(s:A->bool) subring_of k`;
      ASSUME `ring_homomorphism (k,l) (h:A->B)`]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN IC ==> y IN ring_carrier l` (LABEL_TAC "ICc") THENL
   [USE_THEN "ICs" (fun th -> MESON_TAC[th; SUBRING_OF_IMP_SUBSET; SUBSET]);
    ALL_TAC] THEN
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
  SUBGOAL_THEN
   `!w1:B->bool.
        w1 IN W
        ==> ?e. e IN IC /\
                (!w. valuation_subring l w /\
                     (!c. c IN ring_carrier k
                          ==> ((h:A->B) c IN w <=> c IN v))
                     ==> e IN w) /\
                ring_sub l e (ring_1 l) IN
                {z | z IN w1 /\ (z = ring_0 l \/ ~(ring_inv l z IN w1))} /\
                (!w. valuation_subring l w /\
                     (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v)) /\
                     ~(w = w1)
                     ==> e IN {z | z IN w /\
                                   (z = ring_0 l \/ ~(ring_inv l z IN w))})`
  MP_TAC THENL
   [X_GEN_TAC `w1:B->bool` THEN
    USE_THEN "Wdef" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                   `s:A->bool`; `w1:B->bool`]
      VALUATION_SUBRING_OVER_IDEMPOTENT_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:B` THEN
    EXPAND_TAC "IC" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:(B->bool)->B` (LABEL_TAC "EE")) THEN
  SUBGOAL_THEN `!w:B->bool. w IN W ==> ring_mul l (ee w) (x:B) IN IC`
  (LABEL_TAC "TT") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "Wdef" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
    USE_THEN "EE" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN lab4] THEN
    USE_THEN "REL" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "cs") (LABEL_TAC "rw")))) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
      VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN lab8] THEN
    SUBGOAL_THEN
     `(x:B) IN w /\ (ee:(B->bool)->B) w IN w /\ ee w IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "xw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "e2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ICc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> (c:num->A) i IN ring_carrier k /\ c i IN v /\
              (h:A->B) (c i) IN ring_carrier l /\ h (c i) IN IC`
    (LABEL_TAC "ci") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "cs" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "rw" MP_TAC THEN
      REWRITE_TAC[ring_pow; CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT] THEN
      SIMP_TAC[RING_ADD_RZERO; RING_1] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "idem" MATCH_MP_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_SCALED_RELATION THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `\i:num. (h:A->B) (c i)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
      ALL_TAC] THEN
    USE_THEN "rad" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_ADD; RING_SUM]; ALL_TAC] THEN
    X_GEN_TAC `w':B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w':B->bool`]
      VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      LABEL_TAC "mmur'" (last(CONJUNCTS th))) THEN
    ASM_CASES_TAC `w':B->bool = w` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "mmul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `?n'. n = SUC n'` (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC)
    THENL [UNDISCH_TAC `~(n = 0)` THEN MESON_TAC[num_CASES]; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ring_pow] THEN
    SUBGOAL_THEN `(x:B) IN w' /\ (ee:(B->bool)->B) w IN w'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "xw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "e2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "mmur'" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "mmur'" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      USE_THEN "e4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `sx = ring_sum l (W:(B->bool)->bool) (\w. ring_mul l (ee w) (x:B))` THEN
  SUBGOAL_THEN `(sx:B) IN IC /\ sx IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [EXPAND_TAC "sx" THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
      USE_THEN "ICs" (fun th1 -> USE_THEN "TT" (fun th2 ->
        REWRITE_TAC[th1; th2]));
      DISCH_TAC THEN USE_THEN "ICc" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (x:B) sx IN IC` ASSUME_TAC THENL
   [USE_THEN "rad" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) IN W` ASSUME_TAC THENL
     [USE_THEN "Wdef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
      VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN lab8] THEN
    USE_THEN "EE" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN lab4] THEN
    SUBGOAL_THEN `(x:B) IN w /\ (ee:(B->bool)->B) w IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "xw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ICc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `x:B`; `(ee:(B->bool)->B) w`; `sx:B`]
      lemma2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "mneg" MATCH_MP_TAC THEN USE_THEN "madd" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "mmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\w:B->bool. ring_mul l (ee w) (x:B)`;
      `W:(B->bool)->bool`; `w:B->bool`] RING_SUM_DELETE) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REWRITE_RULE[]
     (ISPECL
       [`l:B ring`;
        `\y:B. y IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`]
       RING_SUM_CLOSED)) THEN
    USE_THEN "m0" (fun th -> REWRITE_TAC[th; IN_DELETE]) THEN
    CONJ_TAC THENL [USE_THEN "madd" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
    X_GEN_TAC `w':B->bool` THEN STRIP_TAC THEN
    USE_THEN "mmur" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "EE" (MP_TAC o SPEC `w':B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:B->bool` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:B`; `sx:B`] lemma3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trace and the norm of an element with integral residues.              *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_NORM_INTEGRAL_RESIDUES = prove
 (`!(h:A->B) k l v p s x.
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
        integral_element (subring_generated k v,l) h x /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
             ==> ?n c. (!i. i < n ==> c i IN s) /\
                       ring_add l (ring_pow l x n)
                         (ring_sum l {i | i < n}
                            (\i. ring_mul l (h(c i)) (ring_pow l x i))) IN
                       {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> integral_element (subring_generated k s,k) I
              (algebra_trace (k,l) h x) /\
            integral_element (subring_generated k s,k) I
              (algebra_norm (k,l) h x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_SUBRING_INTEGRAL_RESIDUES) THEN
  MATCH_MP_TAC ALGEBRA_TRACE_NORM_INTEGRAL THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I]);;

(* ------------------------------------------------------------------------- *)
(* From a relation with a unit coefficient to a monic relation: let w be a   *)
(* subring of the field k and vw a valuation subring of l over it along hc   *)
(* that sends the nonunits of w to nonunits. If sum_{i<N} hc(a_i) y^i is a   *)
(* nonunit of vw, with y in vw, the a_i in w and some a_i a unit of w, then  *)
(* y satisfies a monic relation over w modulo the nonunits of vw (divide by  *)
(* the unit coefficient of highest index; the terms above it are nonunits).  *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_RESIDUE_MONIC_SUM = prove
 (`!(hc:A->B) k l w vw y.
        field k /\ ring_homomorphism (k,l) hc /\ w subring_of k /\
        valuation_subring l vw /\
        (!a. a IN w ==> hc a IN vw) /\
        (!a. a IN w /\ (a = ring_0 k \/ ~(ring_inv k a IN w))
             ==> hc a IN
                 {z | z IN vw /\ (z = ring_0 l \/ ~(ring_inv l z IN vw))}) /\
        y IN vw
        ==> !N a. (!i. i < N ==> a i IN w) /\
                  (?i. i < N /\ ~(a i = ring_0 k) /\ ring_inv k (a i) IN w) /\
                  ring_sum l {i | i < N}
                    (\i. ring_mul l (hc (a i)) (ring_pow l y i)) IN
                  {z | z IN vw /\ (z = ring_0 l \/ ~(ring_inv l z IN vw))}
                  ==> ?n c. (!i. i < n ==> c i IN w) /\
                            ring_add l (ring_pow l y n)
                              (ring_sum l {i | i < n}
                                 (\i. ring_mul l (hc (c i)) (ring_pow l y i)))
                            IN {z | z IN vw /\
                                    (z = ring_0 l \/ ~(ring_inv l z IN vw))}`,
  let lemA = prove
   (`!l s t:B.
        s IN ring_carrier l /\ t IN ring_carrier l
        ==> s = ring_add l (ring_add l s t) (ring_neg l t)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemB = prove
   (`!l u s hn yn:B.
        u IN ring_carrier l /\ s IN ring_carrier l /\
        hn IN ring_carrier l /\ yn IN ring_carrier l /\
        ring_mul l u hn = ring_1 l
        ==> ring_add l yn (ring_mul l u s) =
            ring_mul l u (ring_add l s (ring_mul l hn yn))`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and sN =
   `ring_sum l {i | i < N}
      (\i. ring_mul l ((hc:A->B) (a i)) (ring_pow l y i))`
  and tN = `ring_mul l ((hc:A->B) (a (N:num))) (ring_pow l y N)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; "hh"; ""; ""; "cw"; "cn"; ""] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`l:B ring`; `vw:B->bool`]
    VALUATION_SUBRING_NONUNITS_CLAUSES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `m = {z:B | z IN vw /\ (z = ring_0 l \/ ~(ring_inv l z IN vw))}` THEN
  DISCH_THEN(fun th -> EVERY(map2 (fun n c -> LABEL_TAC n c)
   ["ws"; "mw"; "m0"; "m1"; "mneg"; "madd"; "mmul"; "mmur"]
   (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!a:A. a IN w ==> a IN ring_carrier k) /\
    (!z:B. z IN vw ==> z IN ring_carrier l) /\
    (!a:A. a IN ring_carrier k ==> (hc:A->B) a IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[CONJUNCT1 LT]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN X_GEN_TAC `a:num->A` THEN
  REWRITE_TAC[CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "av") (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) MP_TAC)) THEN
  SUBGOAL_THEN
   `!i. i < N
        ==> (a:num->A) i IN w /\ a i IN ring_carrier k /\
            (hc:A->B) (a i) IN ring_carrier l`
  (LABEL_TAC "ai") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:num->A) i IN w` ASSUME_TAC THENL
     [USE_THEN "av" MATCH_MP_TAC THEN UNDISCH_TAC `i < (N:num)` THEN
      ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:num->A) N IN w /\ a N IN ring_carrier k /\
    (hc:A->B) (a N) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [USE_THEN "av" MATCH_MP_TAC THEN ARITH_TAC;
      DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(a:num->A) N = ring_0 k \/ ~(ring_inv k (a N) IN w)` THENL
   [SUBGOAL_THEN (mk_comb(mk_comb(`(IN):B->(B->bool)->bool`,tN),`m:B->bool`))
    ASSUME_TAC THENL
     [USE_THEN "mmur" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      USE_THEN "cn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):B->(B->bool)->bool`,sN),`m:B->bool`))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; sN; tN] lemA) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_SUM; RING_MUL; RING_POW]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "madd" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "IH" (MP_TAC o SPEC `a:num->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i0 = (N:num)` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SMT_TAC[];
      UNDISCH_TAC `i0 < SUC N` THEN UNDISCH_TAC `~(i0 = (N:num))` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  POP_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  SUBGOAL_THEN
   `ring_inv k ((a:num->A) N) IN ring_carrier k /\
    (hc:A->B) (ring_inv k (a N)) IN ring_carrier l /\
    hc (ring_inv k (a N)) IN vw`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `\i:num. ring_mul k (ring_inv k ((a:num->A) N)) (a i)`] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l {i | i < N}
      (\i. ring_mul l ((hc:A->B) (ring_mul k (ring_inv k (a N)) (a i)))
                      (ring_pow l y i)) =
    ring_mul l (hc (ring_inv k (a N)))
      (ring_sum l {i | i < N}
         (\i. ring_mul l (hc (a i)) (ring_pow l y i)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `\i:num. ring_mul l ((hc:A->B) (a i)) (ring_pow l y i)`;
      `(hc:A->B) (ring_inv k (a (N:num)))`; `{i:num | i < N}`]
     RING_SUM_LMUL) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "hh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(hc:A->B) (ring_inv k (a (N:num)))`; sN;
    `(hc:A->B) (a (N:num))`; `ring_pow l (y:B) N`] lemB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUM; RING_POW] THEN
    USE_THEN "hh" (fun th -> ASM_SIMP_TAC
     [GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); FIELD_MUL_LINV;
      MATCH_MP RING_HOMOMORPHISM_1 th]);
    DISCH_THEN SUBST1_TAC THEN USE_THEN "mmul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The same from a polynomial: if p(y) is a nonunit of vw for a polynomial p *)
(* over w with a coefficient that is a unit of w, then y satisfies a monic   *)
(* relation over w modulo the nonunits of vw.                                *)
let VALUATION_SUBRING_RESIDUE_MONIC_RELATION = prove
 (`!(hc:A->B) k l w vw p y.
        field k /\ ring_homomorphism (k,l) hc /\ w subring_of k /\
        valuation_subring l vw /\
        (!a. a IN w ==> hc a IN vw) /\
        (!a. a IN w /\ (a = ring_0 k \/ ~(ring_inv k a IN w))
             ==> hc a IN
                 {z | z IN vw /\ (z = ring_0 l \/ ~(ring_inv l z IN vw))}) /\
        y IN vw /\
        p IN ring_carrier (poly_ring k (:1)) /\ (!i. coeff i p IN w) /\
        (?i. ~(coeff i p = ring_0 k) /\ ring_inv k (coeff i p) IN w) /\
        poly_extend (k,l) hc (\i:1. y) p IN
        {z | z IN vw /\ (z = ring_0 l \/ ~(ring_inv l z IN vw))}
        ==> ?n c. (!i. i < n ==> c i IN w) /\
                  ring_add l (ring_pow l y n)
                    (ring_sum l {i | i < n}
                       (\i. ring_mul l (hc (c i)) (ring_pow l y i))) IN
                  {z | z IN vw /\ (z = ring_0 l \/ ~(ring_inv l z IN vw))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; "cw"; "cn"; ""; ""; "cf"; "un"; "pv"] (CONJUNCTS th))) THEN
  USE_THEN "un" (X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hc:A->B`; `k:A ring`; `l:B ring`; `w:A->bool`;
                 `vw:B->bool`; `y:B`] VALUATION_SUBRING_RESIDUE_MONIC_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`SUC(poly_deg k (p:(1->num)->A) + i0)`;
    `\i. coeff i (p:(1->num)->A)`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `hc:A->B`; `\i:1. (y:B)`; `p:(1->num)->A`;
    `poly_deg k (p:(1->num)->A) + i0`] POLY_EXTEND_UNIVARIATE_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. 0..d = {i | i < SUC d}` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM; LE_0; LT_SUC_LE];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

the_interface := mg_valnorm_integral_saved_interface;;
type_invention_error := mg_valnorm_integral_saved_tie;;
