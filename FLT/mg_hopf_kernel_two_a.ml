(* ========================================================================= *)
(* FUNCTION ORDERS OF A FINITE ABELIAN GROUP OVER AN UNRAMIFIED BASE AT 2    *)
(* ALL OF WHOSE POINTS REDUCE TO THE UNIT POINT: THE SETTING AND THE         *)
(* AVERAGES OVER A SUBGROUP. (First part of the statement that the inertia   *)
(* group at 2 acts through the cyclotomic exponent on the reduction kernel   *)
(* of a finite flat Hopf algebra whose points have a chain of stable         *)
(* subgroups of index 2. No Hopf algebra enters this file.)                  *)
(*                                                                           *)
(* The setting is one predicate, unit_reduction_function_order (k,v,m,d,gs)  *)
(* (H,act) L: a field k of characteristic 0 with a valuation ring v and its  *)
(* ideal m over 2, an unramified principal ideal domain d inside v with the  *)
(* set gs of endomorphisms that fix it (an inertia group), a finite abelian  *)
(* group H with an action of gs, and a set L of k-valued functions on H: a   *)
(* d-algebra, integral, equivariant, closed under the comultiplication       *)
(* f(x y) = sum_i f1 i x * f2 i y, separating, with f x - f 1 in m. The      *)
(* file proves:                                                              *)
(*  - UNIT_REDUCTION_ORDER_FACTS, _SUB, _SUM, _UNIT: first consequences (the *)
(*    value at the unit lies in d; L is closed under differences and finite  *)
(*    d-linear combinations; an element of d congruent to 1 modulo m is      *)
(*    invertible in d).                                                      *)
(*  - RING_SUM_AVERAGE_SWAP: a weighted average of a finite sum of products. *)
(*  - UNIT_REDUCTION_ORDER_AVERAGE: if the averages over a subgroup N of the *)
(*    functions of L lie in d, then for w, f in L the function x |->         *)
(*    (1 / CARD N) * sum_{n in N} w n * f (x n) is in L.                     *)
(*  - GROUP_CHARACTER_FACTS, RING_SUM_SUBGROUP_TRANSLATE, GROUP_CHARACTER_   *)
(*    AVERAGE_TRANSLATE: characters of N (homomorphisms to the units of k),  *)
(*    sums over N under translation, and the homogeneity of the average      *)
(*    against the inverse of a character.                                    *)
(*  - UNIT_REDUCTION_ORDER_CHARACTER_AVERAGE: for a character a of N whose   *)
(*    inverse agrees on N with a function of L, every f in L has an          *)
(*    a-homogeneous average g in L: g (x n) = a n * g x, and g 1 = 1 when    *)
(*    f = a on N.                                                            *)
(* The helpers mt2_ufo_clause, mt2_ufo_fact (the n-th clause of the          *)
(* definition, the n-th fact, as implications) and the tactics MT2_UFO_TAC,  *)
(* MT2_UFO_ASM, MT2_UFO_FACT_TAC, MT2_UFO_FACT_ASM are used by the files     *)
(* that follow.                                                              *)
(*                                                                           *)
(* The file needs Library/ringtheory.ml and Library/ring_groups.ml only; its *)
(* text is read with num on top, then real, then int, and the interface and  *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_hopf_kernel_two_a_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := true;;

let mg_hopf_kernel_two_a_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The setting. k is a field of characteristic 0 with a subring v and an     *)
(* ideal m of v such that 1 is not in m, 2 is in m and the inverse of every  *)
(* element outside v lies in m (a valuation ring with its maximal ideal, of  *)
(* residue characteristic 2); d is a subring of v that is a principal ideal  *)
(* domain, in which the elements of m are the multiples of 2 (an unramified  *)
(* base); gs is a set of endomorphisms of k that fix d, move every element   *)
(* of v by an element of m, and whose common fixed elements in v lie in d    *)
(* (an inertia group with its fixed ring). H is a finite abelian group on    *)
(* which gs acts, and L is a set of k-valued functions on H: closed under    *)
(* sums, products and the constants of d, determined by the values on H,     *)
(* with values in v, equivariant, closed under the comultiplication,         *)
(* separating the points of H, and such that every point reduces to the      *)
(* unit point: f x - f 1 lies in m. (A function order of H over d all of     *)
(* whose points lie in the reduction kernel.)                                *)
(* ------------------------------------------------------------------------- *)

let unit_reduction_function_order = new_definition
 `unit_reduction_function_order
    (k:K ring,v:K->bool,m:K->bool,d:K->bool,gs:(K->K)->bool)
    (H:A group,act:(K->K)->A->A) (L:(A->K)->bool) <=>
        field k /\ ring_char k = 0 /\
        v subring_of k /\ ring_ideal (subring_generated k v) m /\
        ~(ring_1 k IN m) /\ ring_of_num k 2 IN m /\
        (!x. x IN ring_carrier k /\ ~(x IN v) ==> ring_inv k x IN m) /\
        d subring_of k /\ d SUBSET v /\ PID(subring_generated k d) /\
        (!x. x IN d /\ x IN m
             ==> ?y. y IN d /\ x = ring_mul k (ring_of_num k 2) y) /\
        (!x. x IN v /\ (!s. s IN gs ==> s x = x) ==> x IN d) /\
        (!s x. s IN gs /\ x IN d ==> s x = x) /\
        (!s. s IN gs ==> ring_homomorphism (k,k) s) /\
        (!s x. s IN gs /\ x IN v ==> ring_sub k (s x) x IN m) /\
        abelian_group H /\ FINITE(group_carrier H) /\
        (!s x. s IN gs /\ x IN group_carrier H
               ==> act s x IN group_carrier H) /\
        (!s. s IN gs ==> act s (group_id H) = group_id H) /\
        (!s. s IN gs
             ==> ?s'. s' IN gs /\
                      !x. x IN group_carrier H ==> act s' (act s x) = x) /\
        (!f g. f IN L /\ g IN L ==> (\x. ring_add k (f x) (g x)) IN L) /\
        (!f g. f IN L /\ g IN L ==> (\x. ring_mul k (f x) (g x)) IN L) /\
        (!a. a IN d ==> (\x. a) IN L) /\
        (!f g. f IN L /\ (!x. x IN group_carrier H ==> g x = f x)
               ==> g IN L) /\
        (!f x. f IN L /\ x IN group_carrier H ==> f x IN v) /\
        (!f s x. f IN L /\ s IN gs /\ x IN group_carrier H
                 ==> f(act s x) = s(f x)) /\
        (!f. f IN L
             ==> ?n f1 f2.
                   (!i. i < n ==> f1 i IN L /\ f2 i IN L) /\
                   !x y. x IN group_carrier H /\ y IN group_carrier H
                         ==> f(group_mul H x y) =
                             ring_sum k {i:num | i < n}
                               (\i. ring_mul k (f1 i x) (f2 i y))) /\
        (!x y. x IN group_carrier H /\ y IN group_carrier H /\
               (!f. f IN L ==> f x = f y)
               ==> x = y) /\
        (!f x. f IN L /\ x IN group_carrier H
               ==> ring_sub k (f x) (f(group_id H)) IN m)`;;

(* The n-th clause of the definition as an implication (n from 1). *)

let mt2_ufo_clause =
  let ths = CONJUNCTS(UNDISCH(fst(EQ_IMP_RULE
              (SPEC_ALL unit_reduction_function_order)))) in
  fun n -> GEN_ALL(DISCH_ALL(el (n - 1) ths));;

let MT2_UFO_TAC n =
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (mt2_ufo_clause n));;

let MT2_UFO_ASM n =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (mt2_ufo_clause n));;

(* ------------------------------------------------------------------------- *)
(* First consequences of the setting.                                        *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_FACTS = prove
 (`!(k:K ring) v m d gs (H:A group) act L.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L
        ==> integral_domain k /\
            v SUBSET ring_carrier k /\ d SUBSET ring_carrier k /\
            m SUBSET v /\
            (!x y. x IN m /\ y IN m ==> ring_add k x y IN m) /\
            (!x y. x IN m /\ y IN m ==> ring_sub k x y IN m) /\
            (!x. x IN m ==> ring_neg k x IN m) /\
            (!x y. x IN v /\ y IN m ==> ring_mul k x y IN m) /\
            (!n. ring_of_num k n IN d) /\
            (!n. ~(n = 0) ==> ~(ring_of_num k n = ring_0 k)) /\
            (!f x. f IN L /\ x IN group_carrier H
                   ==> f x IN ring_carrier k) /\
            (!f. f IN L ==> f(group_id H) IN d)`,
  let ideal_tac th =
    MP_TAC(ISPECL [`subring_generated k (v:K->bool)`; `m:K->bool`] th) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED;
                    RING_SUB_SUBRING_GENERATED] THEN
    MESON_TAC[] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY MT2_UFO_ASM [1; 2; 3; 4; 8; 9] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:K->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:K->bool) SUBSET ring_carrier k /\
    (d:K->bool) SUBSET ring_carrier k /\ (m:K->bool) SUBSET v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; ring_ideal]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; IN_SUBRING_NUM; RING_OF_NUM_EQ_0;
               DIVIDES_ZERO] THEN
  REPEAT CONJ_TAC THENL
   [ideal_tac IN_RING_IDEAL_ADD; ideal_tac IN_RING_IDEAL_SUB;
    ideal_tac IN_RING_IDEAL_NEG; ideal_tac IN_RING_IDEAL_LMUL;
    REPEAT STRIP_TAC THEN MT2_UFO_ASM 25 THEN ASM_SMT_TAC[SUBSET];
    X_GEN_TAC `f:A->K` THEN DISCH_TAC THEN MT2_UFO_TAC 12 THEN
    CONJ_TAC THENL
     [MT2_UFO_TAC 25 THEN ASM_REWRITE_TAC[GROUP_ID];
      X_GEN_TAC `s:K->K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`f:A->K`; `s:K->K`; `group_id H:A`] o
        MATCH_MP (mt2_ufo_clause 26)) THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o SPEC `s:K->K` o
        MATCH_MP (mt2_ufo_clause 19)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[]]]);;

let mt2_ufo_fact =
  let ths = CONJUNCTS(UNDISCH(SPEC_ALL UNIT_REDUCTION_ORDER_FACTS)) in
  fun n -> GEN_ALL(DISCH_ALL(el (n - 1) ths));;

let MT2_UFO_FACT_TAC n =
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (mt2_ufo_fact n));;

let MT2_UFO_FACT_ASM n =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (mt2_ufo_fact n));;

let UNIT_REDUCTION_ORDER_SUB = prove
 (`!(k:K ring) v m d gs (H:A group) act L f g.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        f IN L /\ g IN L
        ==> (\x. ring_sub k (f x) (g x)) IN L`,
  REPEAT STRIP_TAC THEN MT2_UFO_TAC 24 THEN
  EXISTS_TAC
   `\x:A. ring_add k (f x)
            (ring_mul k (ring_neg k (ring_1 k)) (g x)):K` THEN
  CONJ_TAC THENL
   [MT2_UFO_TAC 21 THEN ASM_REWRITE_TAC[] THEN MT2_UFO_TAC 22 THEN
    ASM_REWRITE_TAC[] THEN MT2_UFO_TAC 23 THEN MT2_UFO_ASM 8 THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_1];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r /\ y IN ring_carrier r
      ==> ring_sub r x y =
          ring_add r x (ring_mul r (ring_neg r (ring_1 r)) (y:K))`) THEN
    MT2_UFO_FACT_ASM 11 THEN ASM_SIMP_TAC[]]);;

let UNIT_REDUCTION_ORDER_SUM = prove
 (`!(k:K ring) v m d gs (H:A group) act L.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L
        ==> !n c f. (!i. i < n ==> c i IN d /\ f i IN L)
                    ==> (\x. ring_sum k {i:num | i < n}
                               (\i. ring_mul k (c i) (f i x))) IN L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN MT2_UFO_TAC 24 THENL
   [EXISTS_TAC `\x:A. ring_0 k:K` THEN
    REWRITE_TAC[CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT] THEN
    MT2_UFO_TAC 23 THEN MT2_UFO_ASM 8 THEN ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LT] o SPEC `n:num`) THEN
  EXISTS_TAC
   `\x:A. ring_add k
            (ring_sum k {i:num | i < n} (\i. ring_mul k (c i) (f i x)))
            (ring_mul k (c n) (f n x)):K` THEN
  CONJ_TAC THENL
   [MT2_UFO_TAC 21 THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LT];
      MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX] THEN MT2_UFO_TAC 23 THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT] THEN
    SUBGOAL_THEN
     `ring_mul k ((c:num->K) n) (f n (x:A)) IN ring_carrier k`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MT2_UFO_FACT_ASM 3 THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      MT2_UFO_FACT_TAC 11 THEN ASM_REWRITE_TAC[]]]);;

let UNIT_REDUCTION_ORDER_UNIT = prove
 (`!(k:K ring) v m d gs (H:A group) act L w.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        w IN d /\ ring_sub k w (ring_1 k) IN m
        ==> ~(w = ring_0 k) /\ ring_inv k w IN d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY MT2_UFO_ASM [1; 5] THEN
  MAP_EVERY MT2_UFO_FACT_ASM [3; 6; 7] THEN
  SUBGOAL_THEN `(w:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_1 k:K IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 k:K = ring_neg k (ring_sub k (ring_0 k) (ring_1 k))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MT2_UFO_TAC 12 THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_inv k (w:K)` o
      MATCH_MP (mt2_ufo_clause 7)) THEN
    ASM_SIMP_TAC[RING_INV; RING_INV_INV; FIELD_UNIT] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 k:K IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 k:K = ring_sub k w (ring_sub k w (ring_1 k))`
    SUBST1_TAC THENL [RING_TAC THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    X_GEN_TAC `s:K->K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:K->K` o MATCH_MP (mt2_ufo_clause 14)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `w:K` o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MT2_UFO_TAC 13 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A weighted average over a finite set of a finite sum of products is the   *)
(* sum of the products with the averages.                                    *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_AVERAGE_SWAP = prove
 (`!(k:K ring) (N:A->bool) p cN w u1 u2.
        FINITE N /\ cN IN ring_carrier k /\
        (!n. n IN N ==> w n IN ring_carrier k) /\
        (!i. i < p ==> u1 i IN ring_carrier k) /\
        (!i n. i < p /\ n IN N ==> u2 i n IN ring_carrier k)
        ==> ring_mul k cN
             (ring_sum k N
               (\n. ring_mul k (w n)
                     (ring_sum k {i:num | i < p}
                       (\i. ring_mul k (u1 i) (u2 i n))))) =
            ring_sum k {i | i < p}
             (\i. ring_mul k
                   (ring_mul k cN
                     (ring_sum k N (\n. ring_mul k (w n) (u2 i n))))
                   (u1 i))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (k:K ring) cN
     (ring_sum k (N:A->bool)
       (\n. ring_sum k {i:num | i < p}
             (\i. ring_mul k (w n) (ring_mul k (u1 i) (u2 i n)))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `\(n:A) (i:num). ring_mul k (w n) (ring_mul k (u1 i) (u2 i n)):K`;
    `N:A->bool`; `{i:num | i < p}`] RING_SUM_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:K ring) {i:num | i < p}
     (\i. ring_mul k cN
           (ring_sum k (N:A->bool)
             (\n. ring_mul k (w n) (ring_mul k (u1 i) (u2 i n)))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[RING_SUM; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum (k:K ring) (N:A->bool)
     (\n. ring_mul k (w n) (ring_mul k (u1 (i:num)) (u2 i n))) =
    ring_mul k (ring_sum k N (\n. ring_mul k (w n) (u2 i n))) (u1 i)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (k:K ring) (N:A->bool)
       (\n. ring_mul k (ring_mul k (w n) (u2 (i:num) n)) (u1 i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r a (ring_mul r b c) =
            ring_mul r (ring_mul r a c) (b:K)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL]];
    MATCH_MP_TAC(RING_RULE
     `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
      ==> ring_mul r a (ring_mul r b c) =
          ring_mul r (ring_mul r a b) (c:K)`) THEN
    ASM_SIMP_TAC[RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Averages over a subgroup N. If the averages over N of the functions of L  *)
(* lie in d, then for w and f in L the weighted average                      *)
(*   x |-> (1 / CARD N) * sum_{n in N} w n * f (x n)                         *)
(* is in L: expand f (x n) by the comultiplication.                          *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_AVERAGE = prove
 (`!(k:K ring) v m d gs (H:A group) act L N w f.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        w IN L /\ f IN L
        ==> (\x. ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                   (ring_sum k N
                     (\n. ring_mul k (w n) (f (group_mul H x n))))) IN L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:A->K` o MATCH_MP (mt2_ufo_clause 27)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (X_CHOOSE_THEN `f1:num->A->K`
   (X_CHOOSE_THEN `f2:num->A->K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_inv k (ring_of_num k (CARD(N:A->bool))):K IN ring_carrier k`
  MP_TAC THENL [SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `cN = ring_inv k (ring_of_num k (CARD(N:A->bool))):K` THEN
  DISCH_TAC THEN MT2_UFO_FACT_ASM 11 THEN MT2_UFO_ASM 17 THEN
  SUBGOAL_THEN `(N:A->bool) SUBSET group_carrier H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(N:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(H:A group)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:A. n IN N ==> n IN group_carrier H` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n0
        ==> ring_mul k cN
             (ring_sum k (N:A->bool)
               (\n. ring_mul k ((w:A->K) n) (f2 i n))) IN d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    MT2_UFO_TAC 22 THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MT2_UFO_TAC 24 THEN
  EXISTS_TAC
   `\x:A. ring_sum k {i:num | i < n0}
           (\i. ring_mul k
                 (ring_mul k cN
                   (ring_sum k (N:A->bool)
                     (\n. ring_mul k ((w:A->K) n) (f2 i n))))
                 (f1 i x)):K` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`] UNIT_REDUCTION_ORDER_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`n0:num`;
      `\i:num. ring_mul k cN
                (ring_sum k (N:A->bool)
                  (\n. ring_mul k ((w:A->K) n) (f2 i n))):K`;
      `f1:num->A->K`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (k:K ring) cN
     (ring_sum k (N:A->bool)
       (\n. ring_mul k ((w:A->K) n)
             (ring_sum k {i:num | i < n0}
               (\i. ring_mul k (f1 i (x:A)) (f2 i n)))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUM_AVERAGE_SWAP THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Characters of a subgroup N of H: homomorphisms from N to the units of k.  *)
(* Sums over N are invariant under translation, and the average of f         *)
(* against the inverse of a character a is a-homogeneous.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_FACTS = prove
 (`!(k:K ring) (H:A group) N a.
        N subgroup_of H /\
        group_homomorphism (subgroup_generated H N,unit_group k) a
        ==> (!n. n IN N ==> ring_unit k (a n) /\ a n IN ring_carrier k) /\
            (!n n'. n IN N /\ n' IN N
                    ==> a(group_mul H n n') = ring_mul k (a n) (a n')) /\
            a(group_id H) = ring_1 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MESON_TAC[RING_UNIT_IN_CARRIER]);;

let RING_SUM_SUBGROUP_TRANSLATE = prove
 (`!(k:K ring) (H:A group) N (G:A->K) n'.
        N subgroup_of H /\ n' IN N
        ==> ring_sum k N (\n. G(group_mul H n' n)) = ring_sum k N G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!n:A. n IN N ==> n IN group_carrier H` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `\n:A. group_mul H n' n`; `G:A->K`;
                 `N:A->bool`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_MUL_LCANCEL]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_TAC THEN EXISTS_TAC `group_mul H (group_inv H n') (y:A)` THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul G x (group_mul G (group_inv G x) y) = (y:A)`) THEN
    ASM_SIMP_TAC[]]);;

let GROUP_CHARACTER_AVERAGE_TRANSLATE = prove
 (`!(k:K ring) (H:A group) N a f x n'.
        N subgroup_of H /\ FINITE N /\
        group_homomorphism (subgroup_generated H N,unit_group k) a /\
        (!y. y IN group_carrier H ==> f y IN ring_carrier k) /\
        x IN group_carrier H /\ n' IN N
        ==> ring_sum k N
             (\n. ring_mul k (ring_inv k (a n))
                    (f (group_mul H (group_mul H x n') n))) =
            ring_mul k (a n')
             (ring_sum k N
               (\n. ring_mul k (ring_inv k (a n))
                      (f (group_mul H x n))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `N:A->bool`; `a:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n:A. n IN N ==> n IN group_carrier H` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(n':A) IN group_carrier H /\ ring_unit k ((a:A->K) n') /\
    a n' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul H x (n':A) IN group_carrier H /\
    ring_inv k ((a:A->K) n') IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `H:A group`; `N:A->bool`;
    `\u:A. ring_mul k (ring_inv k (a u)) (f (group_mul H x u)):K`;
    `n':A`] RING_SUM_SUBGROUP_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[RING_MUL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `n:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; RING_INV_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r u ui = ring_1 r /\ u IN ring_carrier r /\
    ui IN ring_carrier r /\ wi IN ring_carrier r /\ y IN ring_carrier r
    ==> ring_mul r wi y =
        ring_mul r u (ring_mul r (ring_mul r ui wi) (y:K))`) THEN
  ASM_SIMP_TAC[RING_MUL_RINV; RING_INV; GROUP_MUL]);;

let UNIT_REDUCTION_ORDER_CHARACTER_AVERAGE = prove
 (`!(k:K ring) v m d gs (H:A group) act L N a w f.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        group_homomorphism (subgroup_generated H N,unit_group k) a /\
        w IN L /\ (!n. n IN N ==> w n = ring_inv k (a n)) /\ f IN L
        ==> ?g. g IN L /\
                (!x n. x IN group_carrier H /\ n IN N
                       ==> g(group_mul H x n) = ring_mul k (a n) (g x)) /\
                (!x. x IN group_carrier H
                     ==> g x =
                         ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                          (ring_sum k N
                            (\n. ring_mul k (ring_inv k (a n))
                                   (f (group_mul H x n))))) /\
                ((!n. n IN N ==> f n = a n) ==> g(group_id H) = ring_1 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (ring_of_num k (CARD(N:A->bool))):K IN ring_carrier k`
  MP_TAC THENL [SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `w:A->K`; `f:A->K`] UNIT_REDUCTION_ORDER_AVERAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MT2_UFO_FACT_ASM 11 THEN MT2_UFO_FACT_ASM 10 THEN
  MAP_EVERY MT2_UFO_ASM [1; 17] THEN
  ABBREV_TAC `cN = ring_inv k (ring_of_num k (CARD(N:A->bool))):K` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n:A. n IN N ==> n IN group_carrier H` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(N:A->bool) /\ group_id H IN N` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(H:A group)` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      UNDISCH_TAC `(N:A->bool) subgroup_of H` THEN
      SIMP_TAC[subgroup_of]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `N:A->bool`; `a:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:A. y IN group_carrier H ==> (f:A->K) y IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier H
          ==> ring_mul k cN
               (ring_sum k N
                 (\n. ring_mul k ((w:A->K) n) (f (group_mul H x n)))) =
              ring_mul k cN
               (ring_sum k N
                 (\n. ring_mul k (ring_inv k (a n))
                        (f (group_mul H x n))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:A. ring_mul k cN
           (ring_sum k (N:A->bool)
             (\n. ring_mul k ((w:A->K) n) (f (group_mul H x n)))):K` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `n':A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul H x (n':A) IN group_carrier H` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `H:A group`; `N:A->bool`; `a:A->K`; `f:A->K`; `x:A`;
      `n':A`] GROUP_CHARACTER_AVERAGE_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MATCH_MP_TAC(RING_RULE
     `c IN ring_carrier r /\ u IN ring_carrier r /\ t IN ring_carrier r
      ==> ring_mul r c (ring_mul r u t) =
          ring_mul r u (ring_mul r c (t:K))`) THEN
    ASM_SIMP_TAC[RING_SUM];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sum k N
       (\n. ring_mul k ((w:A->K) n) (f (group_mul H (group_id H) n))) =
      ring_sum k N (\n:A. ring_1 k:K)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; RING_MUL_LID; RING_MUL_LINV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM] THEN
    EXPAND_TAC "cN" THEN MATCH_MP_TAC FIELD_MUL_LINV THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    UNDISCH_TAC `group_id H:A IN N` THEN SET_TAC[]]);;

the_interface := mg_hopf_kernel_two_a_saved_interface;;
type_invention_error := mg_hopf_kernel_two_a_saved_tie;;
