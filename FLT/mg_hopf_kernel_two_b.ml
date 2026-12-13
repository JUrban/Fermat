(* ========================================================================= *)
(* FUNCTION ORDERS OVER AN UNRAMIFIED BASE AT 2 ALL OF WHOSE POINTS REDUCE   *)
(* TO THE UNIT POINT, SECOND PART: THE STEP OF INDEX TWO, THE CHARACTERS,    *)
(* AND THE ACTION THROUGH THE EXPONENT.                                      *)
(*                                                                           *)
(* In the setting unit_reduction_function_order (k,v,m,d,gs) (H,act) L of    *)
(* FLT/mg_hopf_kernel_two_a.ml, let c 0 = {1}, c 1, .., c r = H be a         *)
(* chain of subgroups of H stable under gs, each of index at most two in the *)
(* next. The file proves:                                                    *)
(*  - UNIT_REDUCTION_ORDER_CHARACTERS (THEOREM A): every character of H (a   *)
(*    homomorphism from H to the units of k) agrees on H with a function of  *)
(*    L.                                                                     *)
(*  - UNIT_REDUCTION_ORDER_ACTION_POW (THE COROLLARY): if k has square       *)
(*    roots, H is killed by 2^mm and every s in gs raises the 2^mm-th roots  *)
(*    of unity of k to the power n s, then act s x = x^(n s) on H.           *)
(* The proof is an induction along the chain (UNIT_REDUCTION_ORDER_CHAIN_    *)
(* INVARIANT) of two statements on N = c j: the averages over N of the       *)
(* functions of L lie in d, and every character of N agrees on N with a      *)
(* function of L. For a step from N to N2 = N u x0 N:                        *)
(*  - GROUP_CHARACTER_AVERAGE_CONST, UNIT_REDUCTION_ORDER_COMUL_HOMOGENEOUS: *)
(*    the comultiplication of an a-homogeneous function of L can be written  *)
(*    with a-homogeneous functions of L (a a character of N).                *)
(*  - UNIT_REDUCTION_ORDER_NO_ANNIHILATOR: a k-valued measure on H that      *)
(*    kills every function of L is zero.                                     *)
(*  - UNIT_REDUCTION_ORDER_INVARIANT_VALUES: an N-invariant g of L has g x0  *)
(*    in d and g x0 = g 1 + 2 b with b in d.                                 *)
(*  - UNIT_REDUCTION_ORDER_SQRT: an element w of k with w w = 1 + 4 t, t in  *)
(*    d, is 1 + 2 z with z in d (in the place of "a root of unity that is 1  *)
(*    modulo m is 1", which fails at 2).                                     *)
(*  - UNIT_REDUCTION_ORDER_INVARIANT_GENERATOR, _INVARIANT_SEPARATES,        *)
(*    _SIGN_FUNCTION: the differences g x0 - g 1 of the N-invariant          *)
(*    functions form a principal ideal (c0) of d with c0 /= 0, and the       *)
(*    comultiplication of a generator gives a function tw of L that is 1 on  *)
(*    N and -1 on x0 N.                                                      *)
(*  - UNIT_REDUCTION_ORDER_HOMOGENEOUS_VALUES, _CHARACTER_SQUARE: for a      *)
(*    character a of N there is an a-homogeneous xf in L with xf 1 = 1, q =  *)
(*    xf x0 /= 0, g x0 = (g 1 + 2 b) * q for every a-homogeneous g of L, and *)
(*    a (x0 x0) = (1 + 4 t) * q * q.                                         *)
(*  - UNIT_REDUCTION_ORDER_STEP_CHARACTERS, _STEP_AVERAGES: the two          *)
(*    statements pass from N to N2 (a character p of N2 has p x0 = (1 + 2 z) *)
(*    * q and agrees on N2 with (1 + z) * xf - z * tw * xf).                 *)
(* General lemmas: RING_SUM_PRODUCT_AFFINE, RING_SUM_                        *)
(* PRODUCT_AFFINE_PAIRS (sums of products of affine expressions); UNIT_      *)
(* GROUP_CHARACTER_TRIVIAL, UNIT_GROUP_CHARACTER_INV (the trivial and the    *)
(* inverse character); SUBGROUP_INDEX_TWO_STEP, ABELIAN_GROUP_MUL_COSET_     *)
(* PRODUCTS, UNIT_GROUP_CHARACTER_EXTEND_INDEX_TWO (a character of a         *)
(* subgroup of index two extends), UNIT_GROUP_CHARACTERS_SEPARATE_CHAIN (the *)
(* characters separate the points along such a chain when k has square roots *)
(* and 2 /= 0). The tactics MT2_CARRIER_TAC, MT2_RING_TAC, MT2_DOMAIN_TAC,   *)
(* MT2_INDEX_TAC, MT2_ATOM_TAC are aids of the proofs.                       *)
(*                                                                           *)
(* The file needs FLT/mg_hopf_kernel_two_a.ml; its text is read with         *)
(* num on top, then real, then int, and the interface and                    *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_hopf_kernel_two_b_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_hopf_kernel_two_a.ml";;
type_invention_error := true;;

let mg_hopf_kernel_two_b_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The average over N of a constant against a character and its inverse.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_AVERAGE_CONST = prove
 (`!(k:K ring) (N:A->bool) a t.
        field k /\ FINITE N /\ ~(ring_of_num k (CARD N) = ring_0 k) /\
        (!n. n IN N ==> ring_unit k (a n)) /\ t IN ring_carrier k
        ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
             (ring_sum k N
               (\n. ring_mul k (ring_inv k (a n)) (ring_mul k (a n) t))) =
            t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum k N
     (\n:A. ring_mul k (ring_inv k (a n)) (ring_mul k (a n) t)) =
    ring_sum k N (\n:A. t:K)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(RING_RULE
     `ring_mul r ui u = ring_1 r /\ u IN ring_carrier r /\
      ui IN ring_carrier r /\ t IN ring_carrier r
      ==> ring_mul r ui (ring_mul r u t) = (t:K)`) THEN
    ASM_SIMP_TAC[RING_MUL_LINV; RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CONST] THEN MATCH_MP_TAC(RING_RULE
   `ring_mul r ci c = ring_1 r /\ c IN ring_carrier r /\
    ci IN ring_carrier r /\ t IN ring_carrier r
    ==> ring_mul r ci (ring_mul r c t) = (t:K)`) THEN
  ASM_SIMP_TAC[FIELD_MUL_LINV; RING_INV; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The comultiplication of an a-homogeneous function of L can be written     *)
(* with a-homogeneous functions of L: average both factors.                  *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_COMUL_HOMOGENEOUS = prove
 (`!(k:K ring) v m d gs (H:A group) act L N a w xf.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        group_homomorphism (subgroup_generated H N,unit_group k) a /\
        w IN L /\ (!n. n IN N ==> w n = ring_inv k (a n)) /\
        xf IN L /\
        (!x n. x IN group_carrier H /\ n IN N
               ==> xf(group_mul H x n) = ring_mul k (a n) (xf x))
        ==> ?p g1 g2.
              (!i. i < p
                   ==> g1 i IN L /\ g2 i IN L /\
                       (!x n. x IN group_carrier H /\ n IN N
                              ==> g1 i (group_mul H x n) =
                                  ring_mul k (a n) (g1 i x)) /\
                       (!x n. x IN group_carrier H /\ n IN N
                              ==> g2 i (group_mul H x n) =
                                  ring_mul k (a n) (g2 i x))) /\
              !x y. x IN group_carrier H /\ y IN group_carrier H
                    ==> xf(group_mul H x y) =
                        ring_sum k {i:num | i < p}
                          (\i. ring_mul k (g1 i x) (g2 i y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `xf:A->K` o MATCH_MP (mt2_ufo_clause 27)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `f1:num->A->K`
   (X_CHOOSE_THEN `f2:num->A->K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!ff:num->A->K.
        (!i. i < p ==> ff i IN L)
        ==> ?gg. !i. i < p
                     ==> gg i IN L /\
                         (!x n. x IN group_carrier H /\ n IN N
                                ==> gg i (group_mul H x n) =
                                    ring_mul k (a n) (gg i x)) /\
                         (!x. x IN group_carrier H
                              ==> gg i x =
                                  ring_mul k
                                   (ring_inv k (ring_of_num k (CARD N)))
                                   (ring_sum k N
                                     (\n. ring_mul k (ring_inv k (a n))
                                            (ff i (group_mul H x n)))))`
  (LABEL_TAC "avg") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`; `N:A->bool`; `a:A->K`; `w:A->K`;
      `(ff:num->A->K) i`] UNIT_REDUCTION_ORDER_CHARACTER_AVERAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g:A->K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "avg" (fun th ->
    MP_TAC(SPEC `f1:num->A->K` th) THEN MP_TAC(SPEC `f2:num->A->K` th)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:num->A->K` (LABEL_TAC "g2")) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:num->A->K` (LABEL_TAC "g1")) THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `g1:num->A->K`; `g2:num->A->K`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "g1" (MP_TAC o SPEC `i:num`) THEN
    REMOVE_THEN "g2" (MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < p ==> (g1:num->A->K) i IN L /\ (g2:num->A->K) i IN L`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "g1" (MP_TAC o SPEC `i:num`) THEN
    USE_THEN "g2" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MT2_UFO_FACT_ASM 11 THEN MT2_UFO_FACT_ASM 10 THEN
  MAP_EVERY MT2_UFO_ASM [1; 16; 17] THEN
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
  SUBGOAL_THEN `~(ring_of_num k (CARD(N:A->bool)) = ring_0 k:K)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    UNDISCH_TAC `group_id H:A IN N` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `N:A->bool`; `a:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (ring_of_num k (CARD(N:A->bool))):K IN ring_carrier k`
  MP_TAC THENL [SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `cN = ring_inv k (ring_of_num k (CARD(N:A->bool))):K` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x' y. x' IN group_carrier H /\ y IN group_carrier H
           ==> ring_sum k {i:num | i < p}
                (\i. ring_mul k ((g2:num->A->K) i y) (f1 i (x':A))) =
               (xf:A->K) (group_mul H x' y)`
  (LABEL_TAC "I1") THENL
   [MAP_EVERY X_GEN_TAC [`x':A`; `y:A`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {i:num | i < p}
       (\i. ring_mul k
             (ring_mul k cN
               (ring_sum k (N:A->bool)
                 (\n. ring_mul k (ring_inv k ((a:A->K) n))
                        (f2 i (group_mul H y n)))))
             (f1 i (x':A))):K` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "g2" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `N:A->bool`; `p:num`; `cN:K`;
      `\n:A. ring_inv k ((a:A->K) n)`; `\i:num. (f1:num->A->K) i x'`;
      `\(i:num) (n:A). (f2:num->A->K) i (group_mul H y n)`]
      RING_SUM_AVERAGE_SWAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; GROUP_MUL]; ALL_TAC] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    SUBGOAL_THEN
     `ring_sum k (N:A->bool)
       (\n. ring_mul k (ring_inv k ((a:A->K) n))
              (ring_sum k {i:num | i < p}
                (\i. ring_mul k (f1 i (x':A))
                       (f2 i (group_mul H y n))))) =
      ring_sum k N
       (\n. ring_mul k (ring_inv k (a n))
              (ring_mul k (a n) ((xf:A->K) (group_mul H x' y))))`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      TRANS_TAC EQ_TRANS
       `(xf:A->K) (group_mul H x' (group_mul H y n))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL];
        SUBGOAL_THEN
         `group_mul H x' (group_mul H y n) =
          group_mul H (group_mul H x' y) (n:A)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    EXPAND_TAC "cN" THEN MATCH_MP_TAC GROUP_CHARACTER_AVERAGE_CONST THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {i:num | i < p}
     (\i. ring_mul k
           (ring_mul k cN
             (ring_sum k (N:A->bool)
               (\n. ring_mul k (ring_inv k ((a:A->K) n))
                      (f1 i (group_mul H x n)))))
           ((g2:num->A->K) i y)):K` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "g1" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `N:A->bool`; `p:num`; `cN:K`;
    `\n:A. ring_inv k ((a:A->K) n)`; `\i:num. (g2:num->A->K) i y`;
    `\(i:num) (n:A). (f1:num->A->K) i (group_mul H x n)`]
    RING_SUM_AVERAGE_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; GROUP_MUL; RING_MUL; RING_SUM]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
  SUBGOAL_THEN
   `ring_sum k (N:A->bool)
     (\n. ring_mul k (ring_inv k ((a:A->K) n))
            (ring_sum k {i:num | i < p}
              (\i. ring_mul k ((g2:num->A->K) i y)
                     (f1 i (group_mul H x n))))) =
    ring_sum k N
     (\n. ring_mul k (ring_inv k (a n))
            (ring_mul k (a n) ((xf:A->K) (group_mul H x y))))`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "I1" (MP_TAC o SPECL [`group_mul H x (n:A)`; `y:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `group_mul H (group_mul H x n) y =
      group_mul H (group_mul H x y) (n:A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  EXPAND_TAC "cN" THEN MATCH_MP_TAC GROUP_CHARACTER_AVERAGE_CONST THEN
  ASM_SIMP_TAC[GROUP_MUL; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* A measure on H that kills L is zero (L separates the points and is        *)
(* closed under products): multiply by g - g y to make the weight vanish at  *)
(* the points y other than a given one.                                      *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_NO_ANNIHILATOR = prove
 (`!(k:K ring) v m d gs (H:A group) act L lam.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        (!x. x IN group_carrier H ==> lam x IN ring_carrier k) /\
        (!f. f IN L
             ==> ring_sum k (group_carrier H)
                   (\x. ring_mul k (lam x) (f x)) = ring_0 k)
        ==> !x. x IN group_carrier H ==> lam x = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x1:A` THEN DISCH_TAC THEN
  MT2_UFO_FACT_ASM 11 THEN MT2_UFO_FACT_ASM 1 THEN MT2_UFO_ASM 17 THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> s SUBSET (group_carrier H) DELETE (x1:A)
            ==> ?h. (!x. x IN group_carrier H ==> h x IN ring_carrier k) /\
                    ~(h x1 = ring_0 k) /\
                    (!y. y IN s ==> h y = ring_0 k) /\
                    (!f. f IN L
                         ==> ring_sum k (group_carrier H)
                              (\x. ring_mul k ((lam:A->K) x)
                                     (ring_mul k (h x) (f x))) =
                             ring_0 k)`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `\x:A. ring_1 k:K` THEN
      ASM_SIMP_TAC[NOT_IN_EMPTY; RING_1; INTEGRAL_DOMAIN_NONTRIVIAL] THEN
      X_GEN_TAC `f:A->K` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k (group_carrier H)
         (\x:A. ring_mul k (lam x) ((f:A->K) x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `s:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[INSERT_SUBSET; IN_DELETE] THEN
    DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ih"))))) THEN
    SUBGOAL_THEN `!z:A. z IN s ==> z IN group_carrier H` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->bool) SUBSET group_carrier H DELETE x1` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?g. g IN L /\ ~((g:A->K) x1 = g y)` STRIP_ASSUME_TAC
    THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x1:A`; `y:A`] o
        MATCH_MP (mt2_ufo_clause 28)) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(y:A = x1)` THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier H ==> (g:A->K) x IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN s ==> ring_sub k ((g:A->K) z) (g y) IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    EXISTS_TAC
     `\x:A. ring_mul k ((h:A->K) x) (ring_sub k (g x) (g y)):K` THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; INTEGRAL_DOMAIN_MUL_EQ_0;
                 RING_SUB_EQ_0; RING_SUB_REFL; RING_MUL_RZERO;
                 RING_MUL_LZERO] THEN
    X_GEN_TAC `f:A->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier H ==> (f:A->K) x IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (group_carrier H)
       (\x:A. ring_sub k
               (ring_mul k (lam x)
                 (ring_mul k (h x) (ring_mul k (g x) (f x))))
               (ring_mul k (g y)
                 (ring_mul k (lam x) (ring_mul k (h x) ((f:A->K) x))))):K`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(RING_RULE
       `l IN ring_carrier r /\ hh IN ring_carrier r /\
        gx IN ring_carrier r /\ gy IN ring_carrier r /\
        fx IN ring_carrier r
        ==> ring_mul r l (ring_mul r (ring_mul r hh (ring_sub r gx gy)) fx) =
            ring_sub r (ring_mul r l (ring_mul r hh (ring_mul r gx fx)))
                       (ring_mul r gy
                         (ring_mul r l (ring_mul r hh (fx:K))))`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "ih" (fun th ->
      MP_TAC(SPEC `f:A->K` th) THEN
      MP_TAC(SPEC `\x:A. ring_mul k (g x) ((f:A->K) x):K` th)) THEN
    ANTS_TAC THENL
     [MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(group_carrier H) DELETE (x1:A)`) THEN
  ASM_SIMP_TAC[FINITE_DELETE; SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `\x:A. ring_1 k:K`))))) THEN
  ANTS_TAC THENL
   [MT2_UFO_TAC 23 THEN MT2_UFO_ASM 8 THEN ASM_SIMP_TAC[IN_SUBRING_1];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `\x:A. ring_mul k (lam x) (ring_mul k (h x) (ring_1 k)):K`;
    `{x1:A}`; `group_carrier(H:A group)`] RING_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SING_SUBSET; IN_SING; IN_DELETE; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_1; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_SING] THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; RING_MUL_RID;
               INTEGRAL_DOMAIN_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* An N-invariant function of L, at a point x0 that the elements of gs move  *)
(* inside x0 N: its value lies in d and differs from the value at the unit   *)
(* by a multiple of 2.                                                       *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_INVARIANT_VALUES = prove
 (`!(k:K ring) v m d gs (H:A group) act L N x0 g.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        x0 IN group_carrier H /\
        (!s. s IN gs ==> ?n. n IN N /\ act s x0 = group_mul H x0 n) /\
        g IN L /\
        (!x n. x IN group_carrier H /\ n IN N ==> g(group_mul H x n) = g x)
        ==> g x0 IN d /\
            ?b. b IN d /\
                g x0 = ring_add k (g(group_id H))
                                  (ring_mul k (ring_of_num k 2) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MT2_UFO_TAC 12 THEN CONJ_TAC THENL
     [MT2_UFO_TAC 25 THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:K->K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`g:A->K`; `s:K->K`; `x0:A`] o
        MATCH_MP (mt2_ufo_clause 26)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:K->K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  MT2_UFO_FACT_ASM 11 THEN MT2_UFO_FACT_ASM 3 THEN MT2_UFO_FACT_ASM 12 THEN
  MT2_UFO_ASM 8 THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `ring_sub k ((g:A->K) x0) (g(group_id H))` o
    MATCH_MP (mt2_ufo_clause 11)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
      MT2_UFO_TAC 29 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:K` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:K) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `x IN ring_carrier r /\ y IN ring_carrier r /\ t IN ring_carrier r
    ==> ring_sub r x y = t ==> x = ring_add r y (t:K)`) THEN
  ASM_SIMP_TAC[GROUP_ID; RING_MUL; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* A square root of 1 + 4 t with t in d is 1 + 2 z with z in d: z = (w-1)/2  *)
(* satisfies z^2 + z = t, so z lies in v; an element of gs sends w to w or   *)
(* to -w, and in the second case z to -1 - z, which would put 1 in m.        *)
(* (In the place of "a root of unity that is 1 modulo m is 1", which fails   *)
(* at 2.)                                                                    *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_SQRT = prove
 (`!(k:K ring) v m d gs (H:A group) act L t w.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        t IN d /\ w IN ring_carrier k /\
        ring_mul k w w =
        ring_add k (ring_1 k) (ring_mul k (ring_of_num k 4) t)
        ==> ?z. z IN d /\
                w = ring_add k (ring_1 k) (ring_mul k (ring_of_num k 2) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY MT2_UFO_FACT_ASM [1; 2; 3; 4; 6; 7; 8; 9; 10] THEN
  MAP_EVERY MT2_UFO_ASM [1; 3; 5; 6; 8] THEN
  SUBGOAL_THEN `(t:K) IN v` ASSUME_TAC THENL
   [MT2_UFO_ASM 9 THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:K) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k 2:K IN ring_carrier k /\
    ~(ring_of_num k 2:K = ring_0 k) /\ ring_of_num k 2:K IN d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; ARITH_EQ]; ALL_TAC] THEN
  ABBREV_TAC `i2 = ring_inv k (ring_of_num k 2):K` THEN
  SUBGOAL_THEN
   `(i2:K) IN ring_carrier k /\
    ring_mul k (ring_of_num k 2) i2 = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i2" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul k i2 (ring_sub k w (ring_1 k)):K` THEN
  SUBGOAL_THEN `(z:K) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k z z) z = (t:K) /\
    ring_add k (ring_1 k) (ring_mul k (ring_of_num k 2) z) = w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_of_num r 2) i2 = ring_1 r /\
      ring_mul r w w =
      ring_add r (ring_1 r) (ring_mul r (ring_of_num r 4) t) /\
      i2 IN ring_carrier r /\ w IN ring_carrier r /\ t IN ring_carrier r
      ==> ring_add r
           (ring_mul r (ring_mul r i2 (ring_sub r w (ring_1 r)))
                       (ring_mul r i2 (ring_sub r w (ring_1 r))))
           (ring_mul r i2 (ring_sub r w (ring_1 r))) = (t:K) /\
          ring_add r (ring_1 r)
           (ring_mul r (ring_of_num r 2)
             (ring_mul r i2 (ring_sub r w (ring_1 r)))) = w`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:K) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:K` o MATCH_MP (mt2_ufo_clause 7)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z:K = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(ring_0 k:K IN v)` THEN
      ASM_SIMP_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    ABBREV_TAC `zi = ring_inv k (z:K)` THEN
    SUBGOAL_THEN
     `(zi:K) IN ring_carrier k /\ ring_mul k z zi = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "zi" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ring_1 k:K IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 k:K = ring_sub k (ring_mul k (ring_mul k t zi) zi) zi`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r z zi = ring_1 r /\
        ring_add r (ring_mul r z z) z = t /\ z IN ring_carrier r /\
        zi IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_1 r =
            ring_sub r (ring_mul r (ring_mul r t zi) zi) (zi:K)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (t:K) zi IN m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (t:K) zi IN v` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `z:K` THEN ASM_REWRITE_TAC[] THEN MT2_UFO_TAC 12 THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:K->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:K->K` o MATCH_MP (mt2_ufo_clause 14)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:K->K` o MATCH_MP (mt2_ufo_clause 13)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fix") THEN
  FIRST_ASSUM(MP_TAC o SPECL [`s:K->K`; `z:K`] o
    MATCH_MP (mt2_ufo_clause 15)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:K->K) w IN ring_carrier k /\ s z IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k ((s:K->K) w) (s w) = ring_mul k w w`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`w:K`; `w:K`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "fix" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 2) ((s:K->K) z) =
    ring_sub k (s w) (ring_1 k)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(s:K->K) (ring_mul k (ring_of_num k 2) z)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`ring_of_num k 2:K`; `z:K`] o
        MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 2) z = ring_sub k w (ring_1 k:K)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_1 r) (ring_mul r two z) = w /\
        two IN ring_carrier r /\ z IN ring_carrier r /\
        w IN ring_carrier r
        ==> ring_mul r two z = ring_sub r w (ring_1 r:K)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`w:K`; `ring_1 k:K`] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(s:K->K) w`; `w:K`] (INTEGRAL_DOMAIN_RULE
   `!r a b. integral_domain r /\ a IN ring_carrier r /\
            b IN ring_carrier r /\ ring_mul r a a = ring_mul r b b
            ==> a = b \/ a = ring_neg r (b:K)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC(INTEGRAL_DOMAIN_RULE
     `integral_domain k /\ ~(ring_of_num k 2 = ring_0 k) /\
      sz IN ring_carrier k /\ z IN ring_carrier k /\
      w IN ring_carrier k /\
      ring_mul k (ring_of_num k 2) sz = ring_sub k w (ring_1 k) /\
      ring_add k (ring_1 k) (ring_mul k (ring_of_num k 2) z) = w
      ==> sz = (z:K)`) THEN
    UNDISCH_TAC
     `ring_mul k (ring_of_num k 2) ((s:K->K) z) =
      ring_sub k (s w) (ring_1 k)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  UNDISCH_TAC `~(ring_1 k:K IN m)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_1 k:K =
    ring_sub k (ring_neg k (ring_sub k ((s:K->K) z) z))
               (ring_mul k z (ring_of_num k 2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(INTEGRAL_DOMAIN_RULE
     `integral_domain r /\ ~(ring_of_num r 2 = ring_0 r) /\
      sz IN ring_carrier r /\ z IN ring_carrier r /\
      w IN ring_carrier r /\
      ring_mul r (ring_of_num r 2) sz =
      ring_sub r (ring_neg r w) (ring_1 r) /\
      ring_add r (ring_1 r) (ring_mul r (ring_of_num r 2) z) = w
      ==> ring_1 r =
          ring_sub r (ring_neg r (ring_sub r sz z))
                     (ring_mul r z (ring_of_num r 2):K)`) THEN
    UNDISCH_TAC
     `ring_mul k (ring_of_num k 2) ((s:K->K) z) =
      ring_sub k (s w) (ring_1 k)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A sum of products of affine expressions: if G1 i = (u1 i + c1 * w1 i) *   *)
(* q1 and G2 i = (u2 i + c2 * w2 i) * q2, then the sum of the G1 i * G2 i is *)
(* q1 * q2 times                                                             *)
(*   sum u1 u2 + c2 * sum u1 w2 + c1 * sum w1 u2 + c1 * c2 * sum w1 w2.      *)
(* MT2_CARRIER_TAC proves that a ring expression lies in the carrier from    *)
(* the memberships of its leaves among the assumptions; MT2_RING_TAC proves  *)
(* a ring identity (the goal alone, with its own antecedents: the equations  *)
(* among the assumptions are dropped, and the sums of the goal are taken as  *)
(* elements of the carrier) up to such memberships, and MT2_DOMAIN_TAC does  *)
(* the same in an integral domain (with integral_domain k as an antecedent). *)
(* ------------------------------------------------------------------------- *)

let MT2_CARRIER_TAC =
  REPEAT(FIRST
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC;
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC;
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC;
    MATCH_MP_TAC RING_NEG; MATCH_MP_TAC RING_INV]) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_OF_NUM; RING_SUM];;

let mt2_ring_tac rule =
  let is_sum t =
    match t with
      Comb(Comb(Comb(Const("ring_sum",_),_),_),_) -> true
    | _ -> false in
  let rec size t =
    match t with
      Comb(a,b) -> size a + size b
    | Abs(_,b) -> 1 + size b
    | _ -> 1 in
  let abs_tac t (asl,w) =
    if not(free_in t w) then ALL_TAC (asl,w) else
    let v = genvar(type_of t) in
    (MP_TAC(ISPECL [rand(rator(rator t)); rand(rator t); rand t] RING_SUM) THEN
     SPEC_TAC(t,v) THEN GEN_TAC THEN DISCH_TAC) (asl,w) in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  W(fun (asl,w) ->
      let fvs = frees w in
      let tms = filter (fun t -> subset (frees t) fvs) (find_terms is_sum w) in
      MAP_EVERY abs_tac (sort (fun s t -> size s >= size t) tms)) THEN
  W(fun (asl,w) ->
      let th = rule w in
      (MATCH_ACCEPT_TAC th ORELSE
       ((fun gl -> MATCH_MP_TAC th gl) THEN ASM_REWRITE_TAC[])));;

let MT2_RING_TAC = mt2_ring_tac RING_RULE;;

let MT2_DOMAIN_TAC = mt2_ring_tac INTEGRAL_DOMAIN_RULE;;

let RING_SUM_PRODUCT_AFFINE = prove
 (`!(k:K ring) p G1 G2 u1 w1 u2 w2 c1 c2 q1 q2.
        c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
        q1 IN ring_carrier k /\ q2 IN ring_carrier k /\
        (!i. i < p
             ==> u1 i IN ring_carrier k /\ w1 i IN ring_carrier k /\
                 u2 i IN ring_carrier k /\ w2 i IN ring_carrier k /\
                 G1 i =
                 ring_mul k (ring_add k (u1 i) (ring_mul k c1 (w1 i))) q1 /\
                 G2 i =
                 ring_mul k (ring_add k (u2 i) (ring_mul k c2 (w2 i))) q2)
        ==> ring_sum k {i:num | i < p} (\i. ring_mul k (G1 i) (G2 i)) =
            ring_mul k (ring_mul k q1 q2)
             (ring_add k
               (ring_add k
                 (ring_sum k {i | i < p} (\i. ring_mul k (u1 i) (u2 i)))
                 (ring_mul k c2
                   (ring_sum k {i | i < p} (\i. ring_mul k (u1 i) (w2 i)))))
               (ring_add k
                 (ring_mul k c1
                   (ring_sum k {i | i < p} (\i. ring_mul k (w1 i) (u2 i))))
                 (ring_mul k (ring_mul k c1 c2)
                   (ring_sum k {i | i < p}
                     (\i. ring_mul k (w1 i) (w2 i))))))`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT] THEN MT2_RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`G1:num->K`; `G2:num->K`; `u1:num->K`; `w1:num->K`; `u2:num->K`;
    `w2:num->K`; `c1:K`; `c2:K`; `q1:K`; `q2:K`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `i < p` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((G1:num->K) p) (G2 p) IN ring_carrier k /\
    ring_mul k ((u1:num->K) p) (u2 p) IN ring_carrier k /\
    ring_mul k (u1 p) ((w2:num->K) p) IN ring_carrier k /\
    ring_mul k ((w1:num->K) p) (u2 p) IN ring_carrier k /\
    ring_mul k (w1 p) (w2 p) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MT2_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MT2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three sums that occur when a comultiplication sum_i g1 i x * g2 i y   *)
(* is evaluated at two points: a1 i, a2 i are the values at the first point  *)
(* and b1 i = (a1 i + c * s i) * q, b2 i = (a2 i + c * t i) * q those at the *)
(* second.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_PRODUCT_AFFINE_PAIRS = prove
 (`!(k:K ring) p a1 b1 a2 b2 s t c q.
        c IN ring_carrier k /\ q IN ring_carrier k /\
        (!i. i < p
             ==> a1 i IN ring_carrier k /\ s i IN ring_carrier k /\
                 a2 i IN ring_carrier k /\ t i IN ring_carrier k /\
                 b1 i =
                 ring_mul k (ring_add k (a1 i) (ring_mul k c (s i))) q /\
                 b2 i =
                 ring_mul k (ring_add k (a2 i) (ring_mul k c (t i))) q)
        ==> ring_sum k {i:num | i < p} (\i. ring_mul k (b1 i) (a2 i)) =
            ring_mul k q
             (ring_add k
               (ring_sum k {i | i < p} (\i. ring_mul k (a1 i) (a2 i)))
               (ring_mul k c
                 (ring_sum k {i | i < p} (\i. ring_mul k (s i) (a2 i))))) /\
            ring_sum k {i | i < p} (\i. ring_mul k (a1 i) (b2 i)) =
            ring_mul k q
             (ring_add k
               (ring_sum k {i | i < p} (\i. ring_mul k (a1 i) (a2 i)))
               (ring_mul k c
                 (ring_sum k {i | i < p} (\i. ring_mul k (a1 i) (t i))))) /\
            ring_sum k {i | i < p} (\i. ring_mul k (b1 i) (b2 i)) =
            ring_mul k (ring_mul k q q)
             (ring_add k
               (ring_add k
                 (ring_sum k {i | i < p} (\i. ring_mul k (a1 i) (a2 i)))
                 (ring_mul k c
                   (ring_sum k {i | i < p} (\i. ring_mul k (a1 i) (t i)))))
               (ring_add k
                 (ring_mul k c
                   (ring_sum k {i | i < p} (\i. ring_mul k (s i) (a2 i))))
                 (ring_mul k (ring_mul k c c)
                   (ring_sum k {i | i < p} (\i. ring_mul k (s i) (t i))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `b1:num->K`; `a2:num->K`; `a1:num->K`;
      `s:num->K`; `a2:num->K`; `t:num->K`; `c:K`; `ring_0 k:K`; `q:K`;
      `ring_1 k:K`] RING_SUM_PRODUCT_AFFINE);
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `a1:num->K`; `b2:num->K`; `a1:num->K`;
      `s:num->K`; `a2:num->K`; `t:num->K`; `ring_0 k:K`; `c:K`;
      `ring_1 k:K`; `q:K`] RING_SUM_PRODUCT_AFFINE);
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `b1:num->K`; `b2:num->K`; `a1:num->K`;
      `s:num->K`; `a2:num->K`; `t:num->K`; `c:K`; `c:K`; `q:K`; `q:K`]
      RING_SUM_PRODUCT_AFFINE)] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[RING_0; RING_1] THEN X_GEN_TAC `i:num` THEN
     DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     MT2_RING_TAC;
     DISCH_THEN SUBST1_TAC THEN MT2_RING_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The differences g x0 - g 1 of the N-invariant functions g of L form an    *)
(* ideal of d, hence a principal one: there is an invariant g0 with g0 1 = 0 *)
(* and g0 x0 = c0 such that every invariant g has g x0 = g 1 + c0 * t with   *)
(* t in d.                                                                   *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_INVARIANT_GENERATOR = prove
 (`!(k:K ring) v m d gs (H:A group) act L N x0.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        x0 IN group_carrier H /\
        (!s. s IN gs ==> ?n. n IN N /\ act s x0 = group_mul H x0 n)
        ==> ?c0 g0.
              c0 IN d /\ g0 IN L /\
              (!x n. x IN group_carrier H /\ n IN N
                     ==> g0(group_mul H x n) = g0 x) /\
              g0(group_id H) = ring_0 k /\ g0 x0 = c0 /\
              !g. g IN L /\
                  (!x n. x IN group_carrier H /\ n IN N
                         ==> g(group_mul H x n) = g x)
                  ==> ?t. t IN d /\
                          g x0 = ring_add k (g(group_id H))
                                            (ring_mul k c0 t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY MT2_UFO_FACT_ASM [3; 11; 12] THEN
  MAP_EVERY MT2_UFO_ASM [8; 10] THEN
  SUBGOAL_THEN `!x:K. x IN d ==> x IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN L /\
        (!x n. x IN group_carrier H /\ n IN N
               ==> g(group_mul H x n) = g x)
        ==> (g:A->K) x0 IN d /\ g(group_id H) IN d`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `g:A->K` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`; `N:A->bool`; `x0:A`; `g:A->K`]
      UNIT_REDUCTION_ORDER_INVARIANT_VALUES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = {y:K | ?g. g IN L /\
                   (!x n. x IN group_carrier H /\ n IN N
                          ==> g(group_mul H x n) = g x) /\
                   y = ring_sub k (g x0) (g(group_id H:A))}` THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k d) (J:K->bool)` ASSUME_TAC
  THENL
   [REWRITE_TAC[ring_ideal; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:K` THEN
      DISCH_THEN(X_CHOOSE_THEN `g:A->K` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "val" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `\x:A. ring_0 k:K` THEN REWRITE_TAC[] THEN
      SIMP_TAC[RING_SUB_REFL; RING_0] THEN MT2_UFO_TAC 23 THEN
      ASM_SIMP_TAC[IN_SUBRING_0];
      X_GEN_TAC `y:K` THEN
      DISCH_THEN(X_CHOOSE_THEN `g:A->K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `\x:A. ring_mul k (ring_neg k (ring_1 k)) ((g:A->K) x):K` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX] THEN MT2_UFO_TAC 23 THEN
        ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_1];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(g:A->K) x0 IN ring_carrier k /\
          g(group_id H) IN ring_carrier k`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; MT2_RING_TAC]];
      MAP_EVERY X_GEN_TAC [`y1:K`; `y2:K`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g1:A->K` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `g2:A->K` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `\x:A. ring_add k ((g1:A->K) x) (g2 x):K` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MT2_UFO_TAC 21 THEN ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(g1:A->K) x0 IN ring_carrier k /\
          g1(group_id H) IN ring_carrier k /\
          (g2:A->K) x0 IN ring_carrier k /\
          g2(group_id H) IN ring_carrier k`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; MT2_RING_TAC]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:K`; `y:K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:A->K` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\x:A. ring_mul k c ((g:A->K) x):K` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX] THEN MT2_UFO_TAC 23 THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(g:A->K) x0 IN ring_carrier k /\
        g(group_id H) IN ring_carrier k /\ (c:K) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; MT2_RING_TAC]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `J:K->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [PID]) THEN
  ASM_REWRITE_TAC[principal_ideal] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:K` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; ring_divides;
              CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(LABEL_TAC "J") THEN
  SUBGOAL_THEN `(c0:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "J" (MP_TAC o SPEC `c0:K`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_1 k:K` THEN ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID];
    ALL_TAC] THEN
  EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MAP_EVERY EXISTS_TAC
   [`c0:K`; `\x:A. ring_sub k ((g:A->K) x) (g(group_id H)):K`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(g:A->K) x0 IN ring_carrier k /\ g(group_id H) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`; `g:A->K`; `\x:A. (g:A->K)(group_id H)`]
      UNIT_REDUCTION_ORDER_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MT2_UFO_TAC 23 THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g':A->K` THEN STRIP_TAC THEN
  USE_THEN "J"
   (MP_TAC o SPEC `ring_sub k ((g':A->K) x0) (g'(group_id H))`) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `g':A->K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:K` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(g':A->K) x0 IN ring_carrier k /\ g'(group_id H) IN ring_carrier k /\
    (t:K) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; MT2_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The trivial character, and an N-invariant function of L that separates a  *)
(* point x0 outside N from the unit: otherwise the measure "sum over x0 N    *)
(* minus sum over N" would kill L (average f over N).                        *)
(* ------------------------------------------------------------------------- *)

let UNIT_GROUP_CHARACTER_TRIVIAL = prove
 (`!(k:K ring) (H:A group) N.
        group_homomorphism (subgroup_generated H N,unit_group k)
                           (\n. ring_1 k)`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM; RING_UNIT_1] THEN
  SIMP_TAC[RING_MUL_LID; RING_1]);;

let UNIT_REDUCTION_ORDER_INVARIANT_SEPARATES = prove
 (`!(k:K ring) v m d gs (H:A group) act L N x0.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        x0 IN group_carrier H /\ ~(x0 IN N)
        ==> ?g. g IN L /\
                (!x n. x IN group_carrier H /\ n IN N
                       ==> g(group_mul H x n) = g x) /\
                ~(g x0 = g(group_id H))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "all" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
  MAP_EVERY MT2_UFO_FACT_ASM [1; 10; 11] THEN
  MAP_EVERY MT2_UFO_ASM [1; 8; 17] THEN
  SUBGOAL_THEN `!n:A. n IN N ==> n IN group_carrier H` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(N:A->bool) /\ group_id H IN N` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(H:A group)` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      ASM_SIMP_TAC[IN_SUBGROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:A. n IN N ==> ~(group_mul H x0 n IN N)` ASSUME_TAC THENL
   [X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`H:A group`; `N:A->bool`; `x0:A`; `n:A`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k (CARD(N:A->bool)))
               (ring_inv k (ring_of_num k (CARD N))) = ring_1 k:K`
  (LABEL_TAC "nc") THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    UNDISCH_TAC `group_id H:A IN N` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`;
    `\x:A. if x IN N then ring_neg k (ring_1 k)
           else if x IN IMAGE (group_mul H x0) N then ring_1 k
           else ring_0 k:K`] UNIT_REDUCTION_ORDER_NO_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ ~r ==> ~(p /\ q ==> r)`) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    SIMP_TAC[RING_NEG; RING_1; RING_0];
    ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `group_id H:A`) THEN
    ASM_SIMP_TAC[GROUP_ID; RING_NEG_EQ_0; RING_1;
                 INTEGRAL_DOMAIN_NONTRIVIAL]] THEN
  X_GEN_TAC `f:A->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n:A. n IN N
          ==> (f:A->K) (group_mul H x0 n) IN ring_carrier k /\
              f (group_mul H (group_id H) n) IN ring_carrier k /\
              f n IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `\n:A. ring_1 k:K`; `\x:A. ring_1 k:K`; `f:A->K`]
    UNIT_REDUCTION_ORDER_CHARACTER_AVERAGE) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_CHARACTER_TRIVIAL; RING_INV_1] THEN
  ANTS_TAC THENL
   [MT2_UFO_TAC 23 THEN ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (MP_TAC o CONJUNCT1)))) THEN
  SUBGOAL_THEN `(g:A->K) x0 = g(group_id H)` MP_TAC THENL
   [USE_THEN "all" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `n:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `group_id H:A` th) THEN MP_TAC(SPEC `x0:A` th)) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "E") THEN
  ABBREV_TAC
   `h = \x:A. ring_mul k
               (if x IN N then ring_neg k (ring_1 k)
                else if x IN IMAGE (group_mul H x0) N then ring_1 k
                else ring_0 k) ((f:A->K) x):K` THEN
  SUBGOAL_THEN
   `(!n:A. n IN N
           ==> h n = ring_neg k (ring_mul k (ring_1 k)
                       ((f:A->K) (group_mul H (group_id H) n)))) /\
    (!n:A. n IN N
           ==> h (group_mul H x0 n) =
               ring_mul k (ring_1 k) (f (group_mul H x0 n))) /\
    (!x:A. x IN group_carrier H /\ ~(x IN N) /\
           ~(x IN IMAGE (group_mul H x0) N)
           ==> h x = ring_0 k:K)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->K) n IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN MT2_RING_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (N UNION IMAGE (group_mul H x0) N) (h:A->K)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `h:A->K`; `N:A->bool`; `IMAGE (group_mul H (x0:A)) N`]
    RING_SUM_UNION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT s (IMAGE f s) <=> !x:A. x IN s ==> ~(f x IN s)`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k N (h:A->K) =
    ring_neg k (ring_sum k N
     (\n. ring_mul k (ring_1 k) ((f:A->K) (group_mul H (group_id H) n))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k N
       (\n:A. ring_neg k (ring_mul k (ring_1 k)
                ((f:A->K) (group_mul H (group_id H) n))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_NEG THEN ASM_SIMP_TAC[RING_MUL; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (IMAGE (group_mul H x0) N) (h:A->K) =
    ring_sum k N (\n. ring_mul k (ring_1 k) ((f:A->K) (group_mul H x0 n)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `group_mul H (x0:A)`; `h:A->K`; `N:A->bool`]
      RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n1:A`; `n2:A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`H:A group`; `x0:A`; `n1:A`; `n2:A`]
        GROUP_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "nc" MP_TAC THEN USE_THEN "E" MP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_of_num k (CARD(N:A->bool)):K`]
    RING_INV) THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  SPEC_TAC(`ring_inv k (ring_of_num k (CARD(N:A->bool))):K`,`cN:K`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `CARD(N:A->bool)`] RING_OF_NUM) THEN
  SPEC_TAC(`ring_of_num k (CARD(N:A->bool)):K`,`nc:K`) THEN
  GEN_TAC THEN DISCH_TAC THEN MT2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sign function of a step of index two: for x0 outside N with x0 x0 in  *)
(* N that gs moves inside x0 N, there is an N-invariant function tw of L     *)
(* with tw 1 = 1 and tw x0 = -1. The generator c0 = g0 x0 of the ideal of    *)
(* differences is not 0; the comultiplication of g0 at the points 1 and x0   *)
(* gives c0 * (2 + c0 * S) = 0 with S in d, and tw = 1 + S * g0.             *)
(* (MT2_INDEX_TAC "label" adds the instance at i of a labelled assumption    *)
(* "!i. i < p ==> .." to the assumptions, given i < p among them.)           *)
(* ------------------------------------------------------------------------- *)

let MT2_INDEX_TAC lbl =
  USE_THEN lbl (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i < p`)));;

let UNIT_REDUCTION_ORDER_SIGN_FUNCTION = prove
 (`!(k:K ring) v m d gs (H:A group) act L N x0.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        x0 IN group_carrier H /\ ~(x0 IN N) /\ group_mul H x0 x0 IN N /\
        (!s. s IN gs ==> ?n. n IN N /\ act s x0 = group_mul H x0 n)
        ==> ?tw. tw IN L /\
                 (!x n. x IN group_carrier H /\ n IN N
                        ==> tw(group_mul H x n) = tw x) /\
                 tw(group_id H) = ring_1 k /\
                 tw x0 = ring_neg k (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`; `x0:A`]
    UNIT_REDUCTION_ORDER_INVARIANT_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:K` (X_CHOOSE_THEN `g0:A->K`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "inv0") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "div")))))))) THEN
  MAP_EVERY MT2_UFO_FACT_ASM [1; 3; 11; 12] THEN MT2_UFO_ASM 8 THEN
  SUBGOAL_THEN `!x:K. x IN d ==> x IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(c0:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c0:K = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`; `N:A->bool`; `x0:A`]
      UNIT_REDUCTION_ORDER_INVARIANT_SEPARATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    USE_THEN "div" (MP_TAC o SPEC `g:A->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:K`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `(t:K) IN ring_carrier k /\ (g:A->K)(group_id H) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:A->K) (group_mul H x0 x0) = ring_0 k` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(g0:A->K) (group_mul H (group_id H) (group_mul H x0 x0))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL]; ASM_SIMP_TAC[GROUP_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `\n:A. ring_1 k:K`; `\x:A. ring_1 k:K`; `g0:A->K`]
    UNIT_REDUCTION_ORDER_COMUL_HOMOGENEOUS) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_CHARACTER_TRIVIAL; RING_INV_1] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MT2_UFO_TAC 23 THEN ASM_SIMP_TAC[IN_SUBRING_1];
      MAP_EVERY X_GEN_TAC [`x:A`; `n:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `g1:num->A->K`
   (X_CHOOSE_THEN `g2:num->A->K`
     (CONJUNCTS_THEN2 (LABEL_TAC "gg") (LABEL_TAC "comul"))))) THEN
  SUBGOAL_THEN
   `!gg:num->A->K.
        (!i. i < p
             ==> gg i IN L /\
                 (!x n. x IN group_carrier H /\ n IN N
                        ==> gg i (group_mul H x n) =
                            ring_mul k (ring_1 k) (gg i x)))
        ==> ?ss. !i. i < p
                     ==> ss i IN d /\
                         gg i x0 =
                         ring_add k (gg i (group_id H))
                                    (ring_mul k c0 (ss i))`
  (LABEL_TAC "sk") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN USE_THEN "div" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `n:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  REMOVE_THEN "sk" (fun th ->
    MP_TAC(SPEC `g2:num->A->K` th) THEN MP_TAC(SPEC `g1:num->A->K` th)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MT2_INDEX_TAC "gg" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:num->K` (LABEL_TAC "s1")) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MT2_INDEX_TAC "gg" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:num->K` (LABEL_TAC "t2")) THEN
  SUBGOAL_THEN
   `ring_sum k {i:num | i < p} (\i. ring_mul k ((s1:num->K) i) (t2 i)) IN d`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    MT2_INDEX_TAC "s1" THEN MT2_INDEX_TAC "t2" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `\i:num. (g1:num->A->K) i (group_id H)`;
    `\i:num. (g1:num->A->K) i x0`; `\i:num. (g2:num->A->K) i (group_id H)`;
    `\i:num. (g2:num->A->K) i x0`; `s1:num->K`; `t2:num->K`; `c0:K`;
    `ring_1 k:K`] RING_SUM_PRODUCT_AFFINE_PAIRS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MT2_INDEX_TAC "gg" THEN MT2_INDEX_TAC "s1" THEN MT2_INDEX_TAC "t2" THEN
    SUBGOAL_THEN
     `(g1:num->A->K) i (group_id H) IN ring_carrier k /\
      (s1:num->K) i IN ring_carrier k /\
      (g2:num->A->K) i (group_id H) IN ring_carrier k /\
      (t2:num->K) i IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "comul" (fun th ->
    MP_TAC(SPECL [`group_id H:A`; `group_id H:A`] th) THEN
    MP_TAC(SPECL [`x0:A`; `group_id H:A`] th) THEN
    MP_TAC(SPECL [`group_id H:A`; `x0:A`] th) THEN
    MP_TAC(SPECL [`x0:A`; `x0:A`] th)) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[SYM th])) THEN
  ABBREV_TAC
   `sww = ring_sum k {i:num | i < p}
            (\i. ring_mul k ((s1:num->K) i) (t2 i))` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  SUBGOAL_THEN `(sww:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_add k (ring_1 k) (ring_mul k sww c0) = ring_neg k (ring_1 k:K)`
    ASSUME_TAC THENL
     [MP_TAC th THEN UNDISCH_TAC `~(c0:K = ring_0 k)` THEN
      UNDISCH_TAC `integral_domain (k:K ring)` THEN MT2_DOMAIN_TAC;
      ALL_TAC]) THEN
  EXISTS_TAC
   `\x:A. ring_add k (ring_1 k) (ring_mul k sww ((g0:A->K) x)):K` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MT2_UFO_TAC 21 THEN CONJ_TAC THENL
     [MT2_UFO_TAC 23 THEN ASM_SIMP_TAC[IN_SUBRING_1];
      MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX] THEN MT2_UFO_TAC 23 THEN
      ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a character, and the values at x0 of the a-homogeneous     *)
(* functions of L, for a character a of N that agrees on N, as its inverse   *)
(* does, with functions of L: there is an a-homogeneous xf in L with xf 1 =  *)
(* 1 and q = xf x0 not 0 such that every a-homogeneous g of L has g x0 =     *)
(* (g 1 + 2 b) * q with b in d. (With xfb for the inverse character, the     *)
(* products xf * xfb and (g - g 1 * xf) * xfb are N-invariant.)              *)
(* ------------------------------------------------------------------------- *)

let UNIT_GROUP_CHARACTER_INV = prove
 (`!(k:K ring) (H:A group) N a.
        N subgroup_of H /\
        group_homomorphism (subgroup_generated H N,unit_group k) a
        ==> group_homomorphism (subgroup_generated H N,unit_group k)
                               (\n. ring_inv k (a n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(MATCH_MP GROUP_CHARACTER_FACTS th)) THEN
  STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RING_UNIT_INV;
               RING_INV_MUL]);;

let UNIT_REDUCTION_ORDER_HOMOGENEOUS_VALUES = prove
 (`!(k:K ring) v m d gs (H:A group) act L N a x0.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        group_homomorphism (subgroup_generated H N,unit_group k) a /\
        (?f. f IN L /\ !n. n IN N ==> f n = a n) /\
        (?f. f IN L /\ !n. n IN N ==> f n = ring_inv k (a n)) /\
        x0 IN group_carrier H /\
        (!s. s IN gs ==> ?n. n IN N /\ act s x0 = group_mul H x0 n)
        ==> ?xf. xf IN L /\
                 (!x n. x IN group_carrier H /\ n IN N
                        ==> xf(group_mul H x n) = ring_mul k (a n) (xf x)) /\
                 xf(group_id H) = ring_1 k /\
                 xf x0 IN ring_carrier k /\ ~(xf x0 = ring_0 k) /\
                 !g. g IN L /\
                     (!x n. x IN group_carrier H /\ n IN N
                            ==> g(group_mul H x n) = ring_mul k (a n) (g x))
                     ==> ?b. b IN d /\
                             g x0 =
                             ring_mul k
                              (ring_add k (g(group_id H))
                                (ring_mul k (ring_of_num k 2) b))
                              (xf x0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `fa:A->K` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `fb:A->K` STRIP_ASSUME_TAC)
         STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY MT2_UFO_FACT_ASM [1; 3; 8; 11; 12] THEN
  MAP_EVERY MT2_UFO_ASM [1; 6; 8; 9] THEN
  SUBGOAL_THEN
   `(!x:K. x IN d ==> x IN ring_carrier k) /\ (!x:K. x IN d ==> x IN v)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `N:A->bool`; `a:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `a:A->K`; `fb:A->K`; `fa:A->K`]
    UNIT_REDUCTION_ORDER_CHARACTER_AVERAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xf:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hx")
     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `\n:A. ring_inv k ((a:A->K) n)`; `fa:A->K`; `fb:A->K`]
    UNIT_REDUCTION_ORDER_CHARACTER_AVERAGE) THEN
  ASM_SIMP_TAC[UNIT_GROUP_CHARACTER_INV; RING_INV_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `xfb:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hb")
     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(xf:A->K) x0 IN ring_carrier k /\ (xfb:A->K) x0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`; `x0:A`;
    `\x:A. ring_mul k ((xf:A->K) x) (xfb x):K`]
    UNIT_REDUCTION_ORDER_INVARIANT_VALUES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX];
      MAP_EVERY X_GEN_TAC [`x:A`; `n:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul k ((a:A->K) n) (ring_inv k (a n)) = ring_1 k /\
        a n IN ring_carrier k /\ ring_inv k (a n) IN ring_carrier k /\
        (xf:A->K) x IN ring_carrier k /\ (xfb:A->K) x IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_RINV; RING_INV]; ALL_TAC] THEN
      ABBREV_TAC `ai = ring_inv k ((a:A->K) n)` THEN
      UNDISCH_TAC `ring_mul k ((a:A->K) n) ai = ring_1 k` THEN
      MT2_RING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b0:K`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `(b0:K) IN ring_carrier k /\ b0 IN v` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_sub k (ring_mul k ((xf:A->K) x0) (xfb x0)) (ring_1 k) IN m`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k (ring_mul k ((xf:A->K) x0) (xfb x0)) (ring_1 k) =
        ring_mul k b0 (ring_of_num k 2)`
      SUBST1_TAC THENL
       [MP_TAC th THEN MT2_RING_TAC;
        MT2_UFO_FACT_TAC 8 THEN ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`;
    `ring_mul k ((xf:A->K) x0) (xfb x0):K`] UNIT_REDUCTION_ORDER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `xf:A->K` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul k ((xf:A->K) x0) (xfb x0) = ring_0 k)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->K` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->K)(group_id H) IN d /\ g(group_id H) IN ring_carrier k /\
    g x0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`; `x0:A`;
    `\x:A. ring_mul k
            (ring_sub k ((g:A->K) x)
              (ring_mul k (g(group_id H)) ((xf:A->K) x)))
            ((xfb:A->K) x):K`]
    UNIT_REDUCTION_ORDER_INVARIANT_VALUES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
        `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
        `L:(A->K)->bool`; `g:A->K`;
        `\x:A. ring_mul k ((g:A->K)(group_id H)) ((xf:A->K) x):K`]
        UNIT_REDUCTION_ORDER_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX] THEN MT2_UFO_TAC 23 THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A`; `n:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul k ((a:A->K) n) (ring_inv k (a n)) = ring_1 k /\
        a n IN ring_carrier k /\ ring_inv k (a n) IN ring_carrier k /\
        (xf:A->K) x IN ring_carrier k /\ (xfb:A->K) x IN ring_carrier k /\
        (g:A->K) x IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_RINV; RING_INV]; ALL_TAC] THEN
      ABBREV_TAC `ai = ring_inv k ((a:A->K) n)` THEN
      UNDISCH_TAC `ring_mul k ((a:A->K) n) ai = ring_1 k` THEN
      MT2_RING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:K`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1")) o CONJUNCT2) THEN
  SUBGOAL_THEN `(b1:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul k b1 (ring_inv k (ring_mul k ((xf:A->K) x0) (xfb x0))):K` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k ((xf:A->K) x0) (xfb x0))
               (ring_inv k (ring_mul k (xf x0) (xfb x0))) = ring_1 k /\
    ring_inv k (ring_mul k (xf x0) (xfb x0)) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `ui = ring_inv k (ring_mul k ((xf:A->K) x0) (xfb x0))` THEN
  UNDISCH_TAC
   `ring_mul k (ring_mul k ((xf:A->K) x0) (xfb x0)) ui = ring_1 k` THEN
  USE_THEN "h1" MP_TAC THEN MT2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The value of the character at x0 x0: with xf and q = xf x0 as above and   *)
(* x0 x0 in N, a (x0 x0) = (1 + 4 t) * q * q with t in d. (Write the         *)
(* comultiplication of xf with a-homogeneous functions and evaluate it at    *)
(* the points 1 and x0.)                                                     *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_CHARACTER_SQUARE = prove
 (`!(k:K ring) v m d gs (H:A group) act L N a x0.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        group_homomorphism (subgroup_generated H N,unit_group k) a /\
        (?f. f IN L /\ !n. n IN N ==> f n = a n) /\
        (?f. f IN L /\ !n. n IN N ==> f n = ring_inv k (a n)) /\
        x0 IN group_carrier H /\ group_mul H x0 x0 IN N /\
        (!s. s IN gs ==> ?n. n IN N /\ act s x0 = group_mul H x0 n)
        ==> ?xf t.
              xf IN L /\
              (!x n. x IN group_carrier H /\ n IN N
                     ==> xf(group_mul H x n) = ring_mul k (a n) (xf x)) /\
              xf(group_id H) = ring_1 k /\
              xf x0 IN ring_carrier k /\ ~(xf x0 = ring_0 k) /\
              t IN d /\
              a(group_mul H x0 x0) =
              ring_mul k
               (ring_add k (ring_1 k) (ring_mul k (ring_of_num k 4) t))
               (ring_mul k (xf x0) (xf x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `a:A->K`; `x0:A`] UNIT_REDUCTION_ORDER_HOMOGENEOUS_VALUES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `f:A->K` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `f':A->K` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xf:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hx") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "val"))))))) THEN
  MAP_EVERY MT2_UFO_FACT_ASM [1; 3; 11; 12] THEN MT2_UFO_ASM 8 THEN
  SUBGOAL_THEN `!x:K. x IN d ==> x IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2:K = ring_0 k)` ASSUME_TAC THENL
   [MT2_UFO_FACT_TAC 10 THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `N:A->bool`; `a:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `group_mul H x0 (x0:A)` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(xf:A->K) (group_mul H x0 x0) = a (group_mul H x0 x0)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(xf:A->K) (group_mul H (group_id H) (group_mul H x0 x0))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL];
      ASM_SIMP_TAC[GROUP_ID; RING_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `a:A->K`; `f':A->K`; `xf:A->K`]
    UNIT_REDUCTION_ORDER_COMUL_HOMOGENEOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `g1:num->A->K`
   (X_CHOOSE_THEN `g2:num->A->K`
     (CONJUNCTS_THEN2 (LABEL_TAC "gg") (LABEL_TAC "comul"))))) THEN
  SUBGOAL_THEN
   `!gg:num->A->K.
        (!i. i < p
             ==> gg i IN L /\
                 (!x n. x IN group_carrier H /\ n IN N
                        ==> gg i (group_mul H x n) =
                            ring_mul k (a n) (gg i x)))
        ==> ?ss. !i. i < p
                     ==> ss i IN d /\
                         gg i x0 =
                         ring_mul k
                          (ring_add k (gg i (group_id H))
                            (ring_mul k (ring_of_num k 2) (ss i)))
                          ((xf:A->K) x0)`
  (LABEL_TAC "sk") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN USE_THEN "val" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REMOVE_THEN "sk" (fun th ->
    MP_TAC(SPEC `g2:num->A->K` th) THEN MP_TAC(SPEC `g1:num->A->K` th)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MT2_INDEX_TAC "gg" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:num->K` (LABEL_TAC "s1")) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MT2_INDEX_TAC "gg" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:num->K` (LABEL_TAC "t2")) THEN
  SUBGOAL_THEN
   `ring_sum k {i:num | i < p} (\i. ring_mul k ((s1:num->K) i) (t2 i)) IN d`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    MT2_INDEX_TAC "s1" THEN MT2_INDEX_TAC "t2" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `\i:num. (g1:num->A->K) i (group_id H)`;
    `\i:num. (g1:num->A->K) i x0`; `\i:num. (g2:num->A->K) i (group_id H)`;
    `\i:num. (g2:num->A->K) i x0`; `s1:num->K`; `t2:num->K`;
    `ring_of_num k 2:K`; `(xf:A->K) x0`] RING_SUM_PRODUCT_AFFINE_PAIRS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MT2_INDEX_TAC "gg" THEN MT2_INDEX_TAC "s1" THEN MT2_INDEX_TAC "t2" THEN
    ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul H (group_id H) (group_id H:A) = group_id H /\
    group_mul H x0 (group_id H:A) = x0 /\
    group_mul H (group_id H:A) x0 = x0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID]; ALL_TAC] THEN
  REMOVE_THEN "comul" (fun th ->
    MP_TAC(SPECL [`group_id H:A`; `group_id H:A`] th) THEN
    MP_TAC(SPECL [`x0:A`; `group_id H:A`] th) THEN
    MP_TAC(SPECL [`group_id H:A`; `x0:A`] th) THEN
    MP_TAC(SPECL [`x0:A`; `x0:A`] th)) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[SYM th])) THEN
  ABBREV_TAC
   `sww = ring_sum k {i:num | i < p}
            (\i. ring_mul k ((s1:num->K) i) (t2 i))` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  SUBGOAL_THEN `(sww:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(a:A->K) (group_mul H x0 x0) =
      ring_mul k
       (ring_add k (ring_1 k) (ring_mul k (ring_of_num k 4) sww))
       (ring_mul k ((xf:A->K) x0) (xf x0))`
    ASSUME_TAC THENL
     [MP_TAC th THEN UNDISCH_TAC `~(ring_of_num k 2:K = ring_0 k)` THEN
      UNDISCH_TAC `~((xf:A->K) x0 = ring_0 k)` THEN
      UNDISCH_TAC `integral_domain (k:K ring)` THEN MT2_DOMAIN_TAC;
      ALL_TAC]) THEN
  MAP_EVERY EXISTS_TAC [`xf:A->K`; `sww:K`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The step for the characters. Let N be a subgroup of index two in N2, x0   *)
(* in N2 outside N with x0 x0 in N, moved by gs inside x0 N, the averages    *)
(* over N in d, and every character of N equal on N to a function of L.      *)
(* Then every character p of N2 is equal on N2 to a function of L: with xf,  *)
(* q = xf x0 for the restriction of p, p x0 = (1 + 2 z) * q with z in d (the *)
(* square of p x0 / q is 1 + 4 t), and with the sign function tw             *)
(*   f = (1 + z) * xf - z * tw * xf.                                         *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_STEP_CHARACTERS = prove
 (`!(k:K ring) v m d gs (H:A group) act L N N2 x0.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\ N2 subgroup_of H /\ N SUBSET N2 /\
        x0 IN N2 /\ ~(x0 IN N) /\ group_mul H x0 x0 IN N /\
        (!s. s IN gs ==> ?n. n IN N /\ act s x0 = group_mul H x0 n) /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        (!a. group_homomorphism (subgroup_generated H N,unit_group k) a
             ==> ?f. f IN L /\ !n. n IN N ==> f n = a n) /\
        (!y. y IN N2 /\ ~(y IN N) ==> ?n. n IN N /\ y = group_mul H x0 n)
        ==> !a. group_homomorphism (subgroup_generated H N2,unit_group k) a
                ==> ?f. f IN L /\ !y. y IN N2 ==> f y = a y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast ths)) THEN
    LABEL_TAC "d3" (last(butlast ths)) THEN LABEL_TAC "dec" (last ths)) THEN
  X_GEN_TAC `p:A->K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `N2:A->bool`; `p:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pu")
   (CONJUNCTS_THEN2 (LABEL_TAC "pm") ASSUME_TAC)) THEN
  MAP_EVERY MT2_UFO_FACT_ASM [1; 3; 11] THEN MAP_EVERY MT2_UFO_ASM [1; 8] THEN
  SUBGOAL_THEN
   `(!x:K. x IN d ==> x IN ring_carrier k) /\
    (!n:A. n IN N ==> n IN N2) /\
    (!n:A. n IN N2 ==> n IN group_carrier H) /\
    (!n:A. n IN N ==> n IN group_carrier H)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN group_carrier H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n:A. n IN N ==> (p:A->K) n IN ring_carrier k) /\
    p x0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated H N,unit_group k) (p:A->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  USE_THEN "d3" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
   `group_homomorphism (subgroup_generated H N,unit_group k)
                       (p:A->K)`))) THEN
  USE_THEN "d3" (fun th -> ASSUME_TAC(REWRITE_RULE[] (MATCH_MP th
   (MATCH_MP UNIT_GROUP_CHARACTER_INV (CONJ
     (ASSUME `(N:A->bool) subgroup_of H`)
     (ASSUME `group_homomorphism (subgroup_generated H N,unit_group k)
                                 (p:A->K)`)))))) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `p:A->K`; `x0:A`] UNIT_REDUCTION_ORDER_CHARACTER_SQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xf:A->K` (X_CHOOSE_THEN `t:K`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hx")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "sq"))))))))) THEN
  SUBGOAL_THEN
   `?z. z IN d /\
        (p:A->K) x0 =
        ring_mul k
         (ring_add k (ring_1 k) (ring_mul k (ring_of_num k 2) z))
         ((xf:A->K) x0)`
  (X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `ring_mul k ((xf:A->K) x0) (ring_inv k (xf x0)) = ring_1 k /\
      ring_inv k (xf x0) IN ring_carrier k /\ (t:K) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
    ABBREV_TAC `qi = ring_inv k ((xf:A->K) x0)` THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`; `t:K`; `ring_mul k ((p:A->K) x0) qi`]
      UNIT_REDUCTION_ORDER_SQRT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL] THEN
      USE_THEN "pm" (MP_TAC o SPECL [`x0:A`; `x0:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "sq" SUBST1_TAC THEN
      UNDISCH_TAC `ring_mul k ((xf:A->K) x0) qi = ring_1 k` THEN
      MT2_RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mul k ((xf:A->K) x0) qi = ring_1 k` THEN
    SUBGOAL_THEN `(z:K) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MT2_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`; `x0:A`]
    UNIT_REDUCTION_ORDER_SIGN_FUNCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ti")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!n:A. n IN N ==> (xf:A->K) n = p n /\ (tw:A->K) n = ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul H (group_id H) n = n:A` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    USE_THEN "hx" (fun th -> MP_TAC(MP (SPECL [`group_id H:A`; `n:A`] th)
      (CONJ (ISPEC `H:A group` GROUP_ID) (ASSUME `(n:A) IN N`)))) THEN
    USE_THEN "ti" (fun th -> MP_TAC(MP (SPECL [`group_id H:A`; `n:A`] th)
      (CONJ (ISPEC `H:A group` GROUP_ID) (ASSUME `(n:A) IN N`)))) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `\x:A. ring_sub k
           (ring_mul k (ring_add k (ring_1 k) z) ((xf:A->K) x))
           (ring_mul k z (ring_mul k ((tw:A->K) x) (xf x))):K` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`;
      `\x:A. ring_mul k (ring_add k (ring_1 k) z) ((xf:A->K) x):K`;
      `\x:A. ring_mul k z (ring_mul k ((tw:A->K) x) ((xf:A->K) x)):K`]
      UNIT_REDUCTION_ORDER_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX] THEN MT2_UFO_TAC 23 THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_1];
      MT2_UFO_TAC 22 THEN CONJ_TAC THENL
       [MT2_UFO_TAC 23 THEN ASM_REWRITE_TAC[];
        MT2_UFO_TAC 22 THEN ASM_REWRITE_TAC[ETA_AX]]];
    ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN N` THENL
   [SUBGOAL_THEN `(p:A->K) y IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MT2_RING_TAC;
    ALL_TAC] THEN
  USE_THEN "dec" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(p:A->K) n IN ring_carrier k /\ (n:A) IN N2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(xf:A->K) (group_mul H x0 n) = ring_mul k (p n) (xf x0) /\
    (tw:A->K) (group_mul H x0 n) = ring_neg k (ring_1 k) /\
    (p:A->K) (group_mul H x0 n) =
    ring_mul k
     (ring_mul k
       (ring_add k (ring_1 k) (ring_mul k (ring_of_num k 2) z))
       (xf x0))
     (p n)`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MT2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The step for the averages: if the averages over N of the functions of L   *)
(* lie in d, so do those over N2 = N u x0 N. With g the N-invariant average  *)
(* of f, the average over N2 is (g 1 + g x0) / 2 = g 1 + b, where g x0 =     *)
(* g 1 + 2 b (the last step divides by 2: in the integral domain k).         *)
(* (MT2_ATOM_TAC t turns the ring expression t of the goal into a variable   *)
(* known to lie in the carrier of k.)                                        *)
(* ------------------------------------------------------------------------- *)

let MT2_ATOM_TAC tm =
  SUBGOAL_THEN (vsubst [tm,`x:K`] `(x:K) IN ring_carrier (k:K ring)`)
  MP_TAC THENL [MT2_CARRIER_TAC; ALL_TAC] THEN
  SPEC_TAC(tm,genvar(type_of tm)) THEN GEN_TAC THEN DISCH_TAC;;

let UNIT_REDUCTION_ORDER_STEP_AVERAGES = prove
 (`!(k:K ring) v m d gs (H:A group) act L N N2 x0.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        N subgroup_of H /\ N2 subgroup_of H /\ N SUBSET N2 /\
        x0 IN N2 /\ ~(x0 IN N) /\
        (!s. s IN gs ==> ?n. n IN N /\ act s x0 = group_mul H x0 n) /\
        (!f. f IN L
             ==> ring_mul k (ring_inv k (ring_of_num k (CARD N)))
                            (ring_sum k N f) IN d) /\
        (!y. y IN N2 /\ ~(y IN N) ==> ?n. n IN N /\ y = group_mul H x0 n)
        ==> !f. f IN L
                ==> ring_mul k (ring_inv k (ring_of_num k (CARD N2)))
                               (ring_sum k N2 f) IN d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "dec" (last ths)) THEN
  X_GEN_TAC `f:A->K` THEN DISCH_TAC THEN
  MAP_EVERY MT2_UFO_FACT_ASM [1; 3; 10; 11; 12] THEN
  MAP_EVERY MT2_UFO_ASM [1; 8; 17] THEN
  SUBGOAL_THEN
   `(!x:K. x IN d ==> x IN ring_carrier k) /\
    (!n:A. n IN N ==> n IN N2) /\
    (!n:A. n IN N2 ==> n IN group_carrier H) /\
    (!n:A. n IN N ==> n IN group_carrier H)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:A) IN group_carrier H /\ FINITE(N:A->bool) /\ group_id H IN N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(H:A group)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:A. n IN N ==> ~(group_mul H x0 n IN N)` ASSUME_TAC THENL
   [X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`H:A group`; `N:A->bool`; `x0:A`; `n:A`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n1 n2:A. n1 IN N /\ n2 IN N /\ group_mul H x0 n1 = group_mul H x0 n2
              ==> n1 = n2`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n1:A`; `n2:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`H:A group`; `x0:A`; `n1:A`; `n2:A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:A. n IN N
          ==> (f:A->K) (group_mul H x0 n) IN ring_carrier k /\
              f (group_mul H (group_id H) n) IN ring_carrier k /\
              f n IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MT2_UFO_FACT_TAC 11 THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `N2 = N UNION IMAGE (group_mul H (x0:A)) N` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `(y:A) IN N` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dec" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
      STRIP_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(N UNION IMAGE (group_mul H (x0:A)) N) = 2 * CARD N`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`N:A->bool`; `IMAGE (group_mul H (x0:A)) N`]
      CARD_UNION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[SET_RULE
       `s INTER IMAGE f s = {} <=> !x:A. x IN s ==> ~(f x IN s)`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`group_mul H (x0:A)`; `N:A->bool`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k (2 * CARD(N:A->bool)))
               (ring_inv k (ring_of_num k (2 * CARD N))) = ring_1 k:K /\
    ring_mul k (ring_of_num k (CARD(N:A->bool)))
               (ring_inv k (ring_of_num k (CARD N))) = ring_1 k:K`
  (CONJUNCTS_THEN2 (LABEL_TAC "n2" o REWRITE_RULE[RING_OF_NUM_MUL])
                   (LABEL_TAC "nc")) THENL
   [SUBGOAL_THEN `~(CARD(N:A->bool) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0] THEN UNDISCH_TAC `group_id H:A IN N` THEN
      SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN MT2_UFO_FACT_TAC 10 THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `f:A->K`; `N:A->bool`; `IMAGE (group_mul H (x0:A)) N`]
    RING_SUM_UNION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT s (IMAGE f s) <=> !x:A. x IN s ==> ~(f x IN s)`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `group_mul H (x0:A)`; `f:A->K`; `N:A->bool`]
    RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`;
    `\n:A. ring_1 k:K`; `\x:A. ring_1 k:K`; `f:A->K`]
    UNIT_REDUCTION_ORDER_CHARACTER_AVERAGE) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_CHARACTER_TRIVIAL; RING_INV_1] THEN
  ANTS_TAC THENL
   [MT2_UFO_TAC 23 THEN ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "fml" o CONJUNCT1)))) THEN
  SUBGOAL_THEN
   `!x n:A. x IN group_carrier H /\ n IN N
            ==> (g:A->K) (group_mul H x n) = g x`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `n:A`] THEN STRIP_TAC THEN
    USE_THEN "hom" (fun th -> SUBST1_TAC(MP (SPECL [`x:A`; `n:A`] th)
      (CONJ (ASSUME `(x:A) IN group_carrier H`) (ASSUME `(n:A) IN N`)))) THEN
    MATCH_MP_TAC RING_MUL_LID THEN MT2_UFO_FACT_TAC 11 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `N:A->bool`; `x0:A`;
    `g:A->K`] UNIT_REDUCTION_ORDER_INVARIANT_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:K`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b4")) o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_inv k (ring_mul k (ring_of_num k 2)
                               (ring_of_num k (CARD(N:A->bool)))))
     (ring_add k (ring_sum k N (f:A->K))
                 (ring_sum k N (\x. f (group_mul H x0 x)))) =
    ring_add k ((g:A->K) (group_id H)) b`
  SUBST1_TAC THENL
   [ALL_TAC; MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `ring_sum k N (f:A->K) =
    ring_sum k N
     (\n. ring_mul k (ring_1 k) (f (group_mul H (group_id H) n))) /\
    ring_sum k N (\x. (f:A->K) (group_mul H x0 x)) =
    ring_sum k N (\n. ring_mul k (ring_1 k) (f (group_mul H x0 n)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "b4" MP_TAC THEN
  USE_THEN "fml" (fun th -> REWRITE_TAC
   [MP (SPEC `x0:A` th) (ASSUME `(x0:A) IN group_carrier H`);
    MP (SPEC `group_id H:A` th) (ISPEC `H:A group` GROUP_ID)]) THEN
  USE_THEN "nc" MP_TAC THEN USE_THEN "n2" MP_TAC THEN
  MT2_ATOM_TAC
   `ring_inv k (ring_mul k (ring_of_num k 2)
                           (ring_of_num k (CARD(N:A->bool)))):K` THEN
  MT2_ATOM_TAC `ring_inv k (ring_of_num k (CARD(N:A->bool))):K` THEN
  MT2_ATOM_TAC `ring_of_num k (CARD(N:A->bool)):K` THEN
  SUBGOAL_THEN `~(ring_of_num k 2:K = ring_0 k)` MP_TAC THENL
   [MT2_UFO_FACT_TAC 10 THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  UNDISCH_TAC `integral_domain (k:K ring)` THEN MT2_DOMAIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* Subgroups of index two of an abelian group and their characters. If the   *)
(* quotients x / y of the elements of N2 outside N lie in N and x0 is such   *)
(* an element, then x0 x0 lies in N and N2 = N u x0 N                        *)
(* (SUBGROUP_INDEX_TWO_STEP); the products of elements of the cosets N and x *)
(* N (ABELIAN_GROUP_MUL_COSET_PRODUCTS); a character a of N extends to N2    *)
(* with any prescribed value q1 at x0 such that q1 * q1 =                    *)
(* a (x0 x0) (UNIT_GROUP_CHARACTER_EXTEND_INDEX_TWO).                        *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_INDEX_TWO_STEP = prove
 (`!(H:A group) N N2 x0.
        abelian_group H /\ N subgroup_of H /\ N2 subgroup_of H /\
        (!x y. x IN N2 /\ y IN N2 /\ ~(x IN N) /\ ~(y IN N)
               ==> group_div H x y IN N) /\
        x0 IN N2 /\ ~(x0 IN N)
        ==> group_mul H x0 x0 IN N /\
            (!y. y IN N2 /\ ~(y IN N)
                 ==> ?n. n IN N /\ y = group_mul H x0 n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n:A. n IN N2 ==> n IN group_carrier H` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN group_carrier H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `group_mul H x0 x0 = group_div H x0 (group_inv H (x0:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GROUP_INV_INV]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((x0:A) IN N)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x0 = group_inv H (group_inv H (x0:A))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    EXISTS_TAC `group_div H y (x0:A)` THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_CANCEL]]);;

let ABELIAN_GROUP_MUL_COSET_PRODUCTS = prove
 (`!(G:A group) x n n'.
        abelian_group G /\ x IN group_carrier G /\
        n IN group_carrier G /\ n' IN group_carrier G
        ==> group_mul G n (group_mul G x n') =
            group_mul G x (group_mul G n n') /\
            group_mul G (group_mul G x n) n' =
            group_mul G x (group_mul G n n') /\
            group_mul G (group_mul G x n) (group_mul G x n') =
            group_mul G (group_mul G x x) (group_mul G n n')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; ABELIAN_GROUP_MUL_AC] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL]);;

let UNIT_GROUP_CHARACTER_EXTEND_INDEX_TWO = prove
 (`!(k:K ring) (H:A group) N N2 x0 a q1.
        field k /\ abelian_group H /\
        N subgroup_of H /\ N2 subgroup_of H /\ N SUBSET N2 /\
        x0 IN N2 /\ ~(x0 IN N) /\ group_mul H x0 x0 IN N /\
        group_homomorphism (subgroup_generated H N,unit_group k) a /\
        q1 IN ring_carrier k /\ ring_mul k q1 q1 = a(group_mul H x0 x0) /\
        (!y. y IN N2 /\ ~(y IN N) ==> ?n. n IN N /\ y = group_mul H x0 n)
        ==> ?p. group_homomorphism (subgroup_generated H N2,unit_group k) p /\
                (!n. n IN N ==> p n = a n) /\ p x0 = q1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast ths)) THEN
    LABEL_TAC "qq" (last(butlast ths)) THEN LABEL_TAC "dec" (last ths)) THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `N:A->bool`; `a:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "au")
   (CONJUNCTS_THEN2 (LABEL_TAC "am") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!n:A. n IN N ==> n IN N2) /\
    (!n:A. n IN N2 ==> n IN group_carrier H) /\
    (!n:A. n IN N ==> n IN group_carrier H)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN group_carrier H /\ group_id H IN N`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `!n:A. n IN N ==> ~(group_mul H x0 n IN N)` ASSUME_TAC THENL
   [X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`H:A group`; `N:A->bool`; `x0:A`; `n:A`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (q1:K)` ASSUME_TAC THENL
   [USE_THEN "au" (fun th -> MP_TAC(CONJUNCT1(MP
      (SPEC `group_mul H x0 (x0:A)` th)
      (ASSUME `group_mul H x0 (x0:A) IN N`)))) THEN
    USE_THEN "qq" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_UNIT_MUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:A. n IN N ==> (a:A->K) n IN ring_carrier k` ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `p = \y:A. if y IN N then (a:A->K) y
              else ring_mul k q1 (a (group_mul H (group_inv H x0) y))` THEN
  SUBGOAL_THEN
   `(!n:A. n IN N ==> (p:A->K) n = a n) /\
    (!n:A. n IN N ==> p (group_mul H x0 n) = ring_mul k q1 (a n))`
  (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A->K) x0 = q1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul H x0 (group_id H) = x0:A /\
      ring_mul k q1 (ring_1 k) = q1:K`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_RID; RING_MUL_RID]; ALL_TAC] THEN
    USE_THEN "p2" (fun th -> MP_TAC(MP (SPEC `group_id H:A` th)
      (ASSUME `group_id H:A IN N`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `p:A->K` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_CASES_TAC `(y:A) IN N` THENL
     [ASM_SIMP_TAC[];
      USE_THEN "dec" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      ASM_SIMP_TAC[RING_UNIT_MUL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `y':A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(y:A) IN N` THENL
   [ALL_TAC;
    USE_THEN "dec" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))] THEN
  (ASM_CASES_TAC `(y':A) IN N` THENL
    [ALL_TAC;
     USE_THEN "dec" (MP_TAC o SPEC `y':A`) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `n2:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))]) THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_MUL];
    MP_TAC(ISPECL [`H:A group`; `x0:A`; `y:A`; `n2:A`]
      ABELIAN_GROUP_MUL_COSET_PRODUCTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN MT2_RING_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`H:A group`; `x0:A`; `n1:A`; `y':A`]
      ABELIAN_GROUP_MUL_COSET_PRODUCTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN MT2_RING_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`H:A group`; `x0:A`; `n1:A`; `n2:A`]
      ABELIAN_GROUP_MUL_COSET_PRODUCTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN USE_THEN "qq" MP_TAC THEN
    MT2_RING_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Along a chain c 0 = {1}, c 1, .. of subgroups of an abelian group, each   *)
(* of index at most two in the next, the characters with values in a field   *)
(* k with square roots and 2 /= 0 separate the points: for y /= 1 in c j     *)
(* there is a character p of c j with p y /= 1. (Extend a character that     *)
(* separates y in c j, or take the sign character of the step.)              *)
(* ------------------------------------------------------------------------- *)

let UNIT_GROUP_CHARACTERS_SEPARATE_CHAIN = prove
 (`!(k:K ring) (H:A group) c r.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        abelian_group H /\ c 0 = {group_id H} /\
        (!x. x IN ring_carrier k
             ==> ?y. y IN ring_carrier k /\ ring_mul k y y = x) /\
        (!j. j <= r ==> c j subgroup_of H) /\
        (!j. j < r
             ==> c j SUBSET c (SUC j) /\
                 (!x y. x IN c (SUC j) /\ y IN c (SUC j) /\
                        ~(x IN c j) /\ ~(y IN c j)
                        ==> group_div H x y IN c j))
        ==> !j. j <= r
                ==> !y. y IN c j /\ ~(y = group_id H)
                        ==> ?p. group_homomorphism
                                 (subgroup_generated H (c j),unit_group k) p /\
                                ~(p y = ring_1 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast(butlast ths))) THEN
    LABEL_TAC "sqrt" (last(butlast(butlast ths))) THEN
    LABEL_TAC "sub" (last(butlast ths)) THEN
    LABEL_TAC "step" (last ths)) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `j < r /\ j <= r` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SUC j <= r` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  USE_THEN "sub" (fun th ->
    ASSUME_TAC(MP (SPEC `j:num` th) (ASSUME `j <= r`)) THEN
    ASSUME_TAC(MP (SPEC `SUC j` th) (ASSUME `SUC j <= r`))) THEN
  USE_THEN "step" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `j:num` th) (ASSUME `j < r`))) THEN
  SUBGOAL_THEN `!n:A. n IN c (j:num) ==> n IN c (SUC j)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  ASM_CASES_TAC `!x:A. x IN c (SUC j) ==> x IN c j` THENL
   [SUBGOAL_THEN `(c:num->A->bool) (SUC j) = c j`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET];
      USE_THEN "ih" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`H:A group`; `(c:num->A->bool) j`; `(c:num->A->bool) (SUC j)`; `x0:A`]
    SUBGROUP_INDEX_TWO_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")) THEN
  ASM_CASES_TAC `(y:A) IN c (j:num)` THENL
   [USE_THEN "ih" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A->K` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `H:A group`; `(c:num->A->bool) j`; `a:A->K`]
      GROUP_CHARACTER_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `group_mul H x0 (x0:A)` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "sqrt" (MP_TAC o SPEC `(a:A->K) (group_mul H x0 x0)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:K` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `H:A group`; `(c:num->A->bool) j`;
      `(c:num->A->bool) (SUC j)`; `x0:A`; `a:A->K`; `q1:K`]
      UNIT_GROUP_CHARACTER_EXTEND_INDEX_TWO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A->K` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `H:A group`; `(c:num->A->bool) j`;
    `(c:num->A->bool) (SUC j)`; `x0:A`; `\n:A. ring_1 k:K`;
    `ring_neg k (ring_1 k):K`] UNIT_GROUP_CHARACTER_EXTEND_INDEX_TWO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP_CHARACTER_TRIVIAL] THEN CONJ_TAC THENL
     [SIMP_TAC[RING_NEG; RING_1]; MT2_RING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "p1") ASSUME_TAC))) THEN
  EXISTS_TAC `p:A->K` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "dec" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `H:A group`; `(c:num->A->bool) (SUC j)`; `p:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x0:A`; `n:A`] o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_NEG; RING_1] THEN
  UNDISCH_TAC `~(ring_of_num k 2:K = ring_0 k)` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN MT2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The induction along a chain c 0 = {1}, c 1, .., c r of subgroups of H     *)
(* stable under gs, each of index at most two in the next: for every j <= r  *)
(* the averages over c j of the functions of L lie in d, and every character *)
(* of c j agrees on c j with a function of L. (At a step with a point x0 of  *)
(* c (j + 1) outside c j, the elements of gs move x0 inside x0 (c j), since  *)
(* they have inverses in gs and c j is stable.)                              *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_CHAIN_INVARIANT = prove
 (`!(k:K ring) v m d gs (H:A group) act L c r.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        c 0 = {group_id H} /\
        (!j. j <= r
             ==> c j subgroup_of H /\
                 (!s x. s IN gs /\ x IN c j ==> act s x IN c j)) /\
        (!j. j < r
             ==> c j SUBSET c (SUC j) /\
                 (!x y. x IN c (SUC j) /\ y IN c (SUC j) /\
                        ~(x IN c j) /\ ~(y IN c j)
                        ==> group_div H x y IN c j))
        ==> !j. j <= r
                ==> (!f. f IN L
                         ==> ring_mul k
                              (ring_inv k (ring_of_num k (CARD(c j))))
                              (ring_sum k (c j) f) IN d) /\
                    (!a. group_homomorphism
                          (subgroup_generated H (c j),unit_group k) a
                         ==> ?f. f IN L /\ !n. n IN c j ==> f n = a n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast ths)) THEN
    LABEL_TAC "sub" (last(butlast ths)) THEN LABEL_TAC "step" (last ths)) THEN
  MAP_EVERY MT2_UFO_FACT_ASM [11; 12] THEN MAP_EVERY MT2_UFO_ASM [8; 16] THEN
  INDUCT_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `f:A->K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->K) (group_id H) IN ring_carrier k` ASSUME_TAC
      THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_SING; RING_OF_NUM_1; RING_INV_1; RING_SUM_SING;
                   RING_MUL_LID];
      X_GEN_TAC `a:A->K` THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE
       [group_homomorphism; CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP]) THEN
      EXISTS_TAC `\x:A. ring_1 k:K` THEN
      ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
      MT2_UFO_TAC 23 THEN ASM_SIMP_TAC[IN_SUBRING_1]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `j < r /\ j <= r` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SUC j <= r` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d3")) THEN
  USE_THEN "sub" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `j:num` th) (ASSUME `j <= r`)) THEN
    STRIP_ASSUME_TAC(MP (SPEC `SUC j` th) (ASSUME `SUC j <= r`))) THEN
  USE_THEN "step" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `j:num` th) (ASSUME `j < r`))) THEN
  ASM_CASES_TAC `!x:A. x IN c (SUC j) ==> x IN c j` THENL
   [SUBGOAL_THEN `(c:num->A->bool) (SUC j) = c j`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[SUBSET];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`H:A group`; `(c:num->A->bool) j`; `(c:num->A->bool) (SUC j)`; `x0:A`]
    SUBGROUP_INDEX_TWO_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")) THEN
  SUBGOAL_THEN `(x0:A) IN group_carrier H` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`H:A group`; `(c:num->A->bool) (SUC j)`]
      SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN gs
        ==> ?n:A. n IN c (j:num) /\
                  (act:(K->K)->A->A) s x0 = group_mul H x0 n`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:K->K` THEN DISCH_TAC THEN USE_THEN "dec" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:K->K` o MATCH_MP (mt2_ufo_clause 20)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s':K->K`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x0:A`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `~((x0:A) IN c (j:num))` THEN REWRITE_TAC[] THEN
      SUBST1_TAC(SYM th)) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`; `(c:num->A->bool) j`; `(c:num->A->bool) (SUC j)`;
      `x0:A`] UNIT_REDUCTION_ORDER_STEP_AVERAGES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`;
      `gs:(K->K)->bool`; `H:A group`; `act:(K->K)->A->A`;
      `L:(A->K)->bool`; `(c:num->A->bool) j`; `(c:num->A->bool) (SUC j)`;
      `x0:A`] UNIT_REDUCTION_ORDER_STEP_CHARACTERS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* THEOREM A: along such a chain ending in H, every character of H agrees on *)
(* H with a function of L.                                                   *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_CHARACTERS = prove
 (`!(k:K ring) v m d gs (H:A group) act L c r.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        c 0 = {group_id H} /\ c r = group_carrier H /\
        (!j. j <= r
             ==> c j subgroup_of H /\
                 (!s x. s IN gs /\ x IN c j ==> act s x IN c j)) /\
        (!j. j < r
             ==> c j SUBSET c (SUC j) /\
                 (!x y. x IN c (SUC j) /\ y IN c (SUC j) /\
                        ~(x IN c j) /\ ~(y IN c j)
                        ==> group_div H x y IN c j))
        ==> !a. group_homomorphism (H,unit_group k) a
                ==> ?f. f IN L /\ !x. x IN group_carrier H ==> f x = a x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `c:num->A->bool`;
    `r:num`] UNIT_REDUCTION_ORDER_CHAIN_INVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE
   [ASSUME `(c:num->A->bool) r = group_carrier H`;
    SUBGROUP_GENERATED_GROUP_CARRIER]
   (CONJUNCT2(MP (SPEC `r:num` th) (SPEC `r:num` LE_REFL))))));;

(* ------------------------------------------------------------------------- *)
(* THE COROLLARY: if moreover k has square roots, H is killed by 2^mm and    *)
(* every s in gs raises the 2^mm-th roots of unity of k to the power n s,    *)
(* then s acts on H by the power n s. (For a character p of H, equal on H to *)
(* a function of L: p (act s x) = s (p x) = (p x)^(n s) = p (x^(n s)); and   *)
(* the characters of H separate its points.)                                 *)
(* ------------------------------------------------------------------------- *)

let UNIT_REDUCTION_ORDER_ACTION_POW = prove
 (`!(k:K ring) v m d gs (H:A group) act L c r mm n.
        unit_reduction_function_order (k,v,m,d,gs) (H,act) L /\
        (!x. x IN ring_carrier k
             ==> ?y. y IN ring_carrier k /\ ring_mul k y y = x) /\
        c 0 = {group_id H} /\ c r = group_carrier H /\
        (!j. j <= r
             ==> c j subgroup_of H /\
                 (!s x. s IN gs /\ x IN c j ==> act s x IN c j)) /\
        (!j. j < r
             ==> c j SUBSET c (SUC j) /\
                 (!x y. x IN c (SUC j) /\ y IN c (SUC j) /\
                        ~(x IN c j) /\ ~(y IN c j)
                        ==> group_div H x y IN c j)) /\
        (!x. x IN group_carrier H
             ==> group_pow H x (2 EXP mm) = group_id H) /\
        (!s z. s IN gs /\ z IN ring_carrier k /\
               ring_pow k z (2 EXP mm) = ring_1 k
               ==> s z = ring_pow k z (n s))
        ==> !s x. s IN gs /\ x IN group_carrier H
                  ==> act s x = group_pow H x (n s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`s:K->K`; `x:A`] THEN STRIP_TAC THEN
  MAP_EVERY MT2_UFO_ASM [1; 16] THEN
  SUBGOAL_THEN
   `(act:(K->K)->A->A) s x IN group_carrier H /\
    group_pow H (x:A) (n (s:K->K)) IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MT2_UFO_TAC 18 THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[GROUP_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`H:A group`; `(act:(K->K)->A->A) s x`; `group_pow H (x:A) (n (s:K->K))`]
    GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `H:A group`; `c:num->A->bool`; `r:num`]
    UNIT_GROUP_CHARACTERS_SEPARATE_CHAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MT2_UFO_FACT_TAC 10 THEN CONV_TAC NUM_REDUCE_CONV;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_div H ((act:(K->K)->A->A) s x) (group_pow H x (n s))` o
   C MP (SPEC `r:num` LE_REFL) o SPEC `r:num`) THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; GROUP_DIV] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
  X_GEN_TAC `p:A->K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `H:A group`; `group_carrier (H:A group)`; `p:A->K`]
    GROUP_CHARACTER_FACTS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pu")
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `!e. (p:A->K) (group_pow H x e) = ring_pow k (p x) e`
  (LABEL_TAC "pp") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`H:A group`; `unit_group (k:K ring)`; `p:A->K`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `e:num`]) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:A group`; `unit_group (k:K ring)`; `p:A->K`]
    GROUP_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(act:(K->K)->A->A) s x`; `group_pow H (x:A) (n (s:K->K))`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; UNIT_GROUP] THEN
  SUBGOAL_THEN
   `ring_unit k ((p:A->K) x) /\ p x IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "pu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:A->K) (act s x) = ring_pow k (p x) (n (s:K->K))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_MUL_RINV THEN MATCH_MP_TAC RING_UNIT_POW THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `m:K->bool`; `d:K->bool`; `gs:(K->K)->bool`;
    `H:A group`; `act:(K->K)->A->A`; `L:(A->K)->bool`; `c:num->A->bool`;
    `r:num`] UNIT_REDUCTION_ORDER_CHARACTERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->K`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fp"))) THEN
  USE_THEN "fp" (fun th -> REWRITE_TAC[GSYM(MP
    (SPEC `(act:(K->K)->A->A) s x` th)
    (ASSUME `(act:(K->K)->A->A) s x IN group_carrier H`))]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`f:A->K`; `s:K->K`; `x:A`] o
    MATCH_MP (mt2_ufo_clause 26)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "fp" (fun th -> REWRITE_TAC[MP (SPEC `x:A` th)
    (ASSUME `(x:A) IN group_carrier H`)]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "pp" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_SIMP_TAC[]);;

the_interface := mg_hopf_kernel_two_b_saved_interface;;
type_invention_error := mg_hopf_kernel_two_b_saved_tie;;
