(* ========================================================================= *)
(* The basis of powers of a uniformizer in an extension of discrete          *)
(* valuation rings with the same residue field.                              *)
(*                                                                           *)
(* Let r and r' be discrete valuation rings, h : r -> r' a ring homomorphism *)
(* (for a subring the identity), t and t' uniformizers (irreducible          *)
(* elements) of r and r', and d the ramification index: h t = u t'^d for a   *)
(* unit u of r' (ring_associates r' (h t) (ring_pow r' t' d)).               *)
(*                                                                           *)
(*  - t'^k, k <= d, divides a combination sum_(j<d) h(c j) t'^j iff t        *)
(*    divides c j for all j < k (DVR_UNIFORMIZER_POWERS_DIVIDES): the        *)
(*    valuation of a combination is read off from its coefficients. So the   *)
(*    powers t'^j, j < d, are linearly independent over r                    *)
(*    (DVR_UNIFORMIZER_POWERS_INDEPENDENT).                                  *)
(*  - If r' is a finite r-algebra and every element of r' is congruent to    *)
(*    an element of h(r) modulo the nonunits (the residue fields are the     *)
(*    same), then 1, t', .., t'^(d-1) is a basis of r' over r                *)
(*    (DVR_UNIFORMIZER_POWERS_FREE_BASIS; with the degree d found, for h     *)
(*    one-to-one, DVR_UNIFORMIZER_POWERS_FREE_BASIS_EXISTS): by the same     *)
(*    residue field every x is sum_(j<d) h(c j) t'^j + t'^d z, and t'^d z    *)
(*    is h t times an element of r', so Nakayama's lemma gives the span.     *)
(*  - The relation t'^d = sum_(j<d) h(b j) t'^j is of Eisenstein's kind: t   *)
(*    divides every b j and b 0 is a unit times t                            *)
(*    (DVR_UNIFORMIZER_POWERS_EISENSTEIN).                                   *)
(*  - A ring homomorphism f of r into any ring s and an element y of s with  *)
(*    y^d = sum_(j<d) f(b j) y^j extend to a ring homomorphism g of r' with  *)
(*    g o h = f and g t' = y (DVR_UNIFORMIZER_POWERS_ALGEBRA_HOMOMORPHISM):  *)
(*    r' is the quotient of the polynomial ring over r by the relation.      *)
(*                                                                           *)
(* The last statement holds for every ring with a basis of powers of one     *)
(* element (FREE_BASIS_POWERS_ALGEBRA_HOMOMORPHISM, with uniqueness on r' in *)
(* FREE_BASIS_POWERS_ALGEBRA_HOMOMORPHISM_UNIQUE); it rests on the linear    *)
(* map that a free basis defines from the images of the basis elements       *)
(* (FREE_BASIS_LINEAR_EXTENSION).                                            *)
(*                                                                           *)
(* This is the classical description of a totally ramified extension of      *)
(* discrete valuation rings (Serre, Local Fields, Chapter I, Section 6).     *)
(* ========================================================================= *)

let dvr_uniformizer_basis_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := true;;

let dvr_uniformizer_basis_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The linear map defined by a free basis: for a basis q of l over k (by h), *)
(* a ring homomorphism f of k into s and elements e j of s there is a map g  *)
(* of l into s that is additive, satisfies g(h a x) = f a g x, and sends     *)
(* q j to e j.                                                               *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_LINEAR_EXTENSION = prove
 (`!(k:A ring) (l:B ring) (s:C ring) (h:A->B) (f:A->C) n q e.
        ring_homomorphism (k,l) h /\ ring_homomorphism (k,s) f /\
        free_basis (k,l) h n q /\ (!j. j < n ==> e j IN ring_carrier s)
        ==> ?g. (!x. x IN ring_carrier l ==> g x IN ring_carrier s) /\
                (!x x'. x IN ring_carrier l /\ x' IN ring_carrier l
                        ==> g(ring_add l x x') = ring_add s (g x) (g x')) /\
                (!a x. a IN ring_carrier k /\ x IN ring_carrier l
                       ==> g(ring_mul l (h a) x) = ring_mul s (f a) (g x)) /\
                (!j. j < n ==> g(q j) = e j)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `cc = basis_coordinates (k:A ring,l:B ring) h n q` THEN
  SUBGOAL_THEN
   `(!x j. x IN ring_carrier l ==> (cc:B->num->A) x j IN ring_carrier k) /\
    (!x x' j. x IN ring_carrier l /\ x' IN ring_carrier l
              ==> cc (ring_add l x x') j = ring_add k (cc x j) (cc x' j)) /\
    (!a x j. a IN ring_carrier k /\ x IN ring_carrier l
             ==> cc (ring_mul l ((h:A->B) a) x) j = ring_mul k a (cc x j)) /\
    (!i j. j < n
           ==> cc ((q:num->B) j) i = if i = j then ring_1 k else ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cc" THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; BASIS_COORDINATES_ADD;
                 BASIS_COORDINATES_LMUL; BASIS_COORDINATES_BASIS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (f:A->C) a IN ring_carrier s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC
   `\x. ring_sum s {j | j < n}
          (\j. ring_mul s ((f:A->C)((cc:B->num->A) x j)) (e j))` THEN
  REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `x':B`] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD_RDISTRIB]);
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL_ASSOC]);
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {i | i < n}
        (\i. if i = j then (e:num->C) j else ring_0 s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                     MATCH_MP RING_HOMOMORPHISM_0 th;
                     RING_MUL_LID; RING_MUL_LZERO]);
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* Rings with a basis of powers of one element t over r: if t^d is the       *)
(* combination of the lower powers with coefficients b j, a homomorphism f   *)
(* of r into s and a root y in s of the image of this relation extend to a   *)
(* homomorphism g with g t = y. The linear map g with g(t^j) = y^j for       *)
(* j < d satisfies g(t^d) = y^d by the two relations, hence g(t x) = y g(x)  *)
(* on the expansion of x, hence g(t^k x) = y^k g(x) and g(x x') = g x g x'.  *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_POWERS_ALGEBRA_HOMOMORPHISM = prove
 (`!(r:A ring) (r':B ring) (s:C ring) (h:A->B) (f:A->C) t d b y.
        ring_homomorphism (r,r') h /\ ring_homomorphism (r,s) f /\
        t IN ring_carrier r' /\ y IN ring_carrier s /\
        free_basis (r,r') h d (\j. ring_pow r' t j) /\
        (!j. j < d ==> b j IN ring_carrier r) /\
        ring_pow r' t d =
        ring_sum r' {j | j < d}
                 (\j. ring_mul r' (h(b j)) (ring_pow r' t j)) /\
        ring_pow s y d =
        ring_sum s {j | j < d} (\j. ring_mul s (f(b j)) (ring_pow s y j))
        ==> ?g. algebra_homomorphism (r,r',s) (h,f) g /\ g t = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rt") (LABEL_TAC "ry")))))))) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier r') /\
    (!a. a IN ring_carrier r ==> (f:A->C) a IN ring_carrier s) /\
    h(ring_0 r) = ring_0 r' /\ h(ring_1 r) = ring_1 r' /\
    f(ring_0 r) = ring_0 s /\ f(ring_1 r) = ring_1 s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `s:C ring`; `h:A->B`; `f:A->C`;
                 `d:num`; `\j. ring_pow r' (t:B) j`; `\j. ring_pow s (y:C) j`]
        FREE_BASIS_LINEAR_EXTENSION) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->C` (CONJUNCTS_THEN2 (LABEL_TAC "gc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ga") (CONJUNCTS_THEN2 (LABEL_TAC "gl")
     (LABEL_TAC "gb"))))) THEN
  EXISTS_TAC `g:B->C` THEN
  SUBGOAL_THEN `(g:B->C) (ring_0 r') = ring_0 s` (LABEL_TAC "g0") THENL
   [USE_THEN "gl" (MP_TAC o SPECL [`ring_0 r:A`; `ring_0 r':B`]) THEN
    SUBGOAL_THEN
     `ring_mul r' ((h:A->B)(ring_0 r)) (ring_0 r') = ring_0 r' /\
      ring_mul s ((f:A->C)(ring_0 r)) ((g:B->C)(ring_0 r')) = ring_0 s`
     (fun th -> REWRITE_TAC[th; RING_0]) THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m (c:num->A) (x:num->B).
        (!j. j < m ==> c j IN ring_carrier r /\ x j IN ring_carrier r')
        ==> (g:B->C)(ring_sum r' {j | j < m}
                       (\j. ring_mul r' ((h:A->B)(c j)) (x j))) =
            ring_sum s {j | j < m} (\j. ring_mul s ((f:A->C)(c j)) (g(x j)))`
  (LABEL_TAC "gs") THENL
   [INDUCT_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT] THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul r' ((h:A->B)(c(m:num))) (x m) IN ring_carrier r' /\
      ring_mul s ((f:A->C)(c m)) ((g:B->C)(x m)) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:B->C)(ring_pow r' t d) = ring_pow s y d`
  (LABEL_TAC "gd") THENL
   [USE_THEN "rt" SUBST1_TAC THEN USE_THEN "ry" SUBST1_TAC THEN
    USE_THEN "gs" (MP_TAC o SPECL
     [`d:num`; `b:num->A`; `\j. ring_pow r' (t:B) j`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "rt" (K ALL_TAC) THEN REMOVE_THEN "ry" (K ALL_TAC) THEN
  SUBGOAL_THEN `(g:B->C)(ring_1 r') = ring_1 s` (LABEL_TAC "g1") THENL
   [ASM_CASES_TAC `d = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "gd" MP_TAC THEN
      REWRITE_TAC[ring_pow];
      USE_THEN "gb" (MP_TAC o SPEC `0`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `cc = basis_coordinates (r:A ring,r':B ring) h d (\j. ring_pow r' t j)` THEN
  SUBGOAL_THEN
   `(!x j. x IN ring_carrier r' ==> (cc:B->num->A) x j IN ring_carrier r) /\
    (!x. x IN ring_carrier r'
         ==> x = ring_sum r' {j | j < d}
                  (\j. ring_mul r' ((h:A->B)(cc x j)) (ring_pow r' t j)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cm") (LABEL_TAC "ex")) THENL
   [EXPAND_TAC "cc" THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER];
      MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `r':B ring`; `d:num`;
                     `\j. ring_pow r' (t:B) j`; `x:B`]
        BASIS_COORDINATES_EXPAND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r'
        ==> (g:B->C) x =
            ring_sum s {j | j < d}
              (\j. ring_mul s ((f:A->C)((cc:B->num->A) x j))
                              (ring_pow s y j))`
  (LABEL_TAC "gx") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "ex" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [MATCH_MP th (ASSUME `(x:B) IN ring_carrier r'`)]) THEN
    USE_THEN "gs" (MP_TAC o SPECL
     [`d:num`; `(cc:B->num->A) x`; `\j. ring_pow r' (t:B) j`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r'
        ==> (g:B->C)(ring_mul r' t x) = ring_mul s y (g x)`
  (LABEL_TAC "gt") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul r' t x =
      ring_sum r' {j | j < d}
        (\j. ring_mul r' ((h:A->B)((cc:B->num->A) x j))
                         (ring_pow r' t (SUC j)))`
    SUBST1_TAC THENL
     [USE_THEN "ex" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [MATCH_MP th (ASSUME `(x:B) IN ring_carrier r'`)]) THEN
      MP_TAC(ISPECL
       [`h:A->B`; `r:A ring`; `r':B ring`; `{j:num | j < d}`;
        `(cc:B->num->A) x`; `\j. ring_pow r' (t:B) j`; `t:B`]
       EXTENSION_MUL_LINCOMB) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POW] THEN
      DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ring_pow];
      ALL_TAC] THEN
    USE_THEN "gx" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:B) IN ring_carrier r'`)]) THEN
    USE_THEN "gs" (MP_TAC o SPECL
     [`d:num`; `(cc:B->num->A) x`; `\j. ring_pow r' (t:B) (SUC j)`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:B->C)(ring_pow r' t (SUC j)) = ring_pow s y (SUC j)`
    SUBST1_TAC THENL
     [ASM_CASES_TAC `SUC j = d` THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "gb" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[ring_pow] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul s a (ring_mul s y z):C = ring_mul s y (ring_mul s a z)`) THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. x IN ring_carrier r'
          ==> (g:B->C)(ring_mul r' (ring_pow r' t k) x) =
              ring_mul s (ring_pow s y k) (g x)`
  (LABEL_TAC "gk") THENL
   [INDUCT_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_pow] THENL
     [ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[algebra_homomorphism; ring_homomorphism] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN
   `!x x'. x IN ring_carrier r' /\ x' IN ring_carrier r'
           ==> (g:B->C)(ring_mul r' x x') = ring_mul s (g x) (g x')`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `x':B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul r' x x' =
      ring_sum r' {j | j < d}
        (\j. ring_mul r' ((h:A->B)((cc:B->num->A) x j))
                         (ring_mul r' (ring_pow r' t j) x'))`
    SUBST1_TAC THENL
     [USE_THEN "ex" (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
        [MATCH_MP th (ASSUME `(x:B) IN ring_carrier r'`)]) THEN
      MP_TAC(ISPECL
       [`h:A->B`; `r:A ring`; `r':B ring`; `{j:num | j < d}`;
        `(cc:B->num->A) x`; `\j. ring_pow r' (t:B) j`; `x':B`]
       EXTENSION_LINCOMB_MUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POW];
      ALL_TAC] THEN
    USE_THEN "gx" (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
      [MATCH_MP th (ASSUME `(x:B) IN ring_carrier r'`)]) THEN
    USE_THEN "gs" (MP_TAC o SPECL
     [`d:num`; `(cc:B->num->A) x`;
      `\j. ring_mul r' (ring_pow r' (t:B) j) x'`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_SUM];
    ALL_TAC] THEN
  REMOVE_THEN "gx" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (g:B->C)((h:A->B) a) = f a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REMOVE_THEN "gl" (MP_TAC o SPECL [`a:A`; `ring_1 r':B`]) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "ga" (MP_TAC o SPECL [`x:B`; `ring_neg r' x:B`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG] THEN
    MP_TAC(ISPECL [`s:C ring`; `(g:B->C) x`; `(g:B->C)(ring_neg r' x)`]
      RING_ADD_EQ_0) THEN
    ASM_SIMP_TAC[RING_NEG] THEN MESON_TAC[];
    REMOVE_THEN "gt" (MP_TAC o SPEC `ring_1 r':B`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID]]);;

(* Two such homomorphisms that agree at t agree on r'.                       *)

let FREE_BASIS_POWERS_ALGEBRA_HOMOMORPHISM_UNIQUE = prove
 (`!(r:A ring) (r':B ring) (s:C ring) (h:A->B) (f:A->C) t d g g'.
        ring_homomorphism (r,r') h /\ t IN ring_carrier r' /\
        free_basis (r,r') h d (\j. ring_pow r' t j) /\
        algebra_homomorphism (r,r',s) (h,f) g /\
        algebra_homomorphism (r,r',s) (h,f) g' /\ g t = g' t
        ==> !x. x IN ring_carrier r' ==> g x = g' x`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `!j. j < d ==> (h:A->B)(c j) IN ring_carrier r' /\
                  ring_pow r' (t:B) j IN ring_carrier r'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:B->C. ring_homomorphism (r',s) k /\
             (!a. a IN ring_carrier r ==> k((h:A->B) a) = (f:A->C) a)
             ==> k(ring_sum r' {j | j < d}
                    (\j. ring_mul r' (h((c:num->A) j)) (ring_pow r' t j))) =
                 ring_sum s {j | j < d}
                    (\j. ring_mul s (f(c j)) (ring_pow s (k t) j))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `k:B->C` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th]));;

(* ------------------------------------------------------------------------- *)
(* Discrete valuation rings r -> r' (by h) with uniformizers t, t' and       *)
(* h t = unit * t'^d. A combination sum_(j<d) h(c j) t'^j is divisible by    *)
(* t'^k, k <= d, iff t divides c j for j < k: if j < k is the first index    *)
(* with c j a unit, all other terms are divisible by t'^(j+1) and the term   *)
(* h(c j) t'^j is not.                                                       *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIFORMIZER_POWERS_DIVIDES = prove
 (`!(r:A ring) (r':B ring) (h:A->B) t t' d k c.
        DVR r /\ DVR r' /\ ring_homomorphism (r,r') h /\
        ring_irreducible r t /\ ring_irreducible r' t' /\
        ring_associates r' (h t) (ring_pow r' t' d) /\
        k <= d /\ (!j. j < d ==> c j IN ring_carrier r)
        ==> (ring_divides r' (ring_pow r' t' k)
               (ring_sum r' {j | j < d}
                    (\j. ring_mul r' (h(c j)) (ring_pow r' t' j))) <=>
             !j. j < k ==> ring_divides r t (c j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(r':B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ (t':B) IN ring_carrier r' /\
    ~(t' = ring_0 r') /\ ~ring_unit r' t'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier r'`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a n. ring_divides r t a /\ n <= d
          ==> ring_divides r' (ring_pow r' t' n) ((h:A->B) a)`
  (LABEL_TAC "low") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC RING_DIVIDES_TRANS `ring_pow r' (t':B) d` THEN
    ASM_SIMP_TAC[RING_DIVIDES_POW_LE] THEN
    TRANS_TAC RING_DIVIDES_TRANS `(h:A->B) t` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ring_associates];
      ASM_SMT_TAC[RING_DIVIDES_HOMOMORPHIC_IMAGE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `tm = \j. ring_mul r' ((h:A->B)(c j)) (ring_pow r' (t':B) j)` THEN
  SUBGOAL_THEN `!j. j < d ==> (tm:num->B) j IN ring_carrier r'`
  ASSUME_TAC THENL
   [EXPAND_TAC "tm" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j n. j < d /\ n <= j
          ==> ring_divides r' (ring_pow r' t' n) ((tm:num->B) j)`
  (LABEL_TAC "high") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "tm" THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_POW_LE];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit r' ((h:A->B)(c(j:num)))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE; LTE_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN `j:num < d` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_divides r' (ring_pow r' t' (j + 1)) ((tm:num->B) j)`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`r':B ring`; `ring_sum r' {i:num | i < d} (tm:num->B)`;
        `ring_sub r' (ring_sum r' {i:num | i < d} (tm:num->B)) (tm(j:num))`;
        `ring_pow r' (t':B) (j + 1)`] RING_DIVIDES_SUB) THEN
      ASM_SIMP_TAC[RING_SUM; RING_RULE
       `ring_sub r s (ring_sub r s x):B = x`] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [TRANS_TAC RING_DIVIDES_TRANS `ring_pow r' (t':B) k` THEN
        ASM_SIMP_TAC[RING_DIVIDES_POW_LE; ARITH_RULE `j < k ==> j + 1 <= k`];
        MP_TAC(ISPECL [`r':B ring`; `tm:num->B`; `{i:num | i < d}`; `j:num`]
          RING_SUM_DELETE) THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL
         [`r':B ring`; `ideal_generated r' {ring_pow r' (t':B) (j + 1)}`;
          `{i:num | i < d} DELETE j`; `tm:num->B`] IN_RING_IDEAL_SUM) THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SING_EQ;
                     RING_POW] THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_CASES_TAC `i:num < j` THENL
         [EXPAND_TAC "tm" THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
          ASM_SIMP_TAC[RING_POW] THEN USE_THEN "low" MATCH_MP_TAC THEN
          CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
          USE_THEN "ih" (MP_TAC o SPEC `i:num`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
          USE_THEN "high" MATCH_MP_TAC THEN ASM_ARITH_TAC]];
      EXPAND_TAC "tm" THEN REWRITE_TAC[GSYM ADD1; ring_pow] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_RMUL2; RING_POW;
                   INTEGRAL_DOMAIN_POW_EQ_0] THEN
      MP_TAC(ISPECL [`r':B ring`; `(h:A->B)(c(j:num))`; `t':B`]
        RING_DIVIDES_UNIT) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r':B ring`;
                   `ideal_generated r' {ring_pow r' (t':B) k}`;
                   `{j:num | j < d}`; `tm:num->B`] IN_RING_IDEAL_SUM) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SING_EQ;
                 RING_POW] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num < k` THENL
     [EXPAND_TAC "tm" THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
      ASM_SIMP_TAC[RING_POW] THEN USE_THEN "low" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      USE_THEN "high" MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

(* So a vanishing combination has all coefficients divisible by t; dividing  *)
(* by h t and repeating, by every power of t: they vanish.                   *)

let DVR_UNIFORMIZER_POWERS_INDEPENDENT = prove
 (`!(r:A ring) (r':B ring) (h:A->B) t t' d c.
        DVR r /\ DVR r' /\ ring_homomorphism (r,r') h /\
        ring_irreducible r t /\ ring_irreducible r' t' /\
        ring_associates r' (h t) (ring_pow r' t' d) /\
        (!j. j < d ==> c j IN ring_carrier r) /\
        ring_sum r' {j | j < d}
             (\j. ring_mul r' (h(c j)) (ring_pow r' t' j)) = ring_0 r'
        ==> !j. j < d ==> c j = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(r:A ring) /\ integral_domain(r':B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ ~(t = ring_0 r) /\ ~ring_unit r t /\
    (t':B) IN ring_carrier r' /\ ~(t' = ring_0 r')`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier r') /\
    ~(h t = ring_0 r')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_ASSOCIATES_EQ_0) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (c:num->A).
        (!j. j < d ==> c j IN ring_carrier r) /\
        ring_sum r' {j | j < d}
             (\j. ring_mul r' ((h:A->B)(c j)) (ring_pow r' t' j)) = ring_0 r'
        ==> !j. j < d ==> ring_divides r (ring_pow r t n) (c j)`
  (LABEL_TAC "all") THENL
   [INDUCT_TAC THEN X_GEN_TAC `b:num->A` THEN STRIP_TAC THENL
     [REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[RING_UNIT_DIVIDES_ANY; RING_UNIT_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `t:A`; `t':B`;
                   `d:num`; `d:num`; `b:num->A`]
        DVR_UNIFORMIZER_POWERS_DIVIDES) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    ASM_SIMP_TAC[RING_DIVIDES_0; RING_POW] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[ring_divides]) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b':num->A` (LABEL_TAC "bq")) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b':num->A`) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`r':B ring`; `(h:A->B) t`] THEN
      ASM_SIMP_TAC[RING_SUM; RING_0; RING_MUL_RZERO] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REMOVE_THEN "bq" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL_ASSOC;
                     RING_POW]);
      DISCH_THEN(LABEL_TAC "dv") THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REMOVE_THEN "bq" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
      MATCH_MP_TAC RING_DIVIDES_LMUL2 THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `(c:num->A) j`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `u:A`] THEN STRIP_TAC THEN
  USE_THEN "all" (MP_TAC o SPECL [`SUC n`; `c:num->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[ring_pow] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r t (ring_pow r t n):A = ring_mul r (ring_pow r t n) t`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_SYM; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`; `t:A`] RING_DIVIDES_UNIT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The same residue field: every element of r' is congruent to an element of *)
(* h(r) modulo the nonunits. Then every x is, for every k, a combination of  *)
(* the powers of t' below k with coefficients in r plus a multiple of t'^k   *)
(* (the expansion in powers of the uniformizer).                             *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIFORMIZER_EXPANSION = prove
 (`!(r:A ring) (r':B ring) (h:A->B) t' k x.
        DVR r' /\ ring_homomorphism (r,r') h /\ ring_irreducible r' t' /\
        (!x. x IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\
                     ~ring_unit r' (ring_sub r' x (h a))) /\
        x IN ring_carrier r'
        ==> ?c z. (!j. c j IN ring_carrier r) /\ z IN ring_carrier r' /\
                  x = ring_add r'
                       (ring_sum r' {j | j < k}
                          (\j. ring_mul r' (h(c j)) (ring_pow r' t' j)))
                       (ring_mul r' (ring_pow r' t' k) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rs") MP_TAC)))) THEN
  SUBGOAL_THEN `(t':B) IN ring_carrier r'` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier r'`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r'
        ==> ?a z. a IN ring_carrier r /\ z IN ring_carrier r' /\
                  x = ring_add r' ((h:A->B) a) (ring_mul r' t' z)`
  (LABEL_TAC "res") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REMOVE_THEN "rs" (MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r':B ring`; `t':B`; `ring_sub r' y ((h:A->B) a)`]
      DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) THEN
    ASM_SIMP_TAC[RING_SUB] THEN REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `z:B`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `ha IN ring_carrier r /\ y IN ring_carrier r
      ==> y:B = ring_add r ha (ring_sub r y ha)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`x:B`,`x:B`) THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THENL
   [MAP_EVERY EXISTS_TAC [`(\j. ring_0 r):num->A`; `x:B`] THEN
    ASM_SIMP_TAC[RING_0; RING_SUM_CLAUSES_NUMSEG_LT; ring_pow; RING_MUL_LID;
                 RING_ADD_LZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A`
   (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
  USE_THEN "res" (MP_TAC o SPEC `z:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A`
   (X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`\j. if j = k then a else (c:num->A) j`; `z':B`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  SUBGOAL_THEN
   `ring_sum r' {j | j < k}
      (\j. ring_mul r' ((h:A->B)(if j = k then a else c j))
                       (ring_pow r' t' j)) =
    ring_sum r' {j | j < k}
      (\j. ring_mul r' (h(c j)) (ring_pow r' t' j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM; ARITH_RULE `j < k ==> ~(j = k)`];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  MATCH_MP_TAC(RING_RULE
   `s IN ring_carrier r /\ tk IN ring_carrier r /\ ha IN ring_carrier r /\
    t IN ring_carrier r /\ z IN ring_carrier r
    ==> ring_add r s (ring_mul r tk (ring_add r ha (ring_mul r t z))):B =
        ring_add r (ring_add r s (ring_mul r ha tk))
                   (ring_mul r (ring_mul r t tk) z)`) THEN
  ASM_SIMP_TAC[RING_SUM; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The basis. For k = d the multiple of t'^d is h t times an element of r',  *)
(* and t lies in the Jacobson radical of r: by Nakayama's lemma for the      *)
(* finite r-module r' the combinations of the t'^j, j < d, are all of r'.    *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIFORMIZER_POWERS_FREE_BASIS = prove
 (`!(r:A ring) (r':B ring) (h:A->B) t t' d.
        DVR r /\ DVR r' /\ finite_algebra (r,r') h /\
        ring_irreducible r t /\ ring_irreducible r' t' /\
        ring_associates r' (h t) (ring_pow r' t' d) /\
        (!x. x IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\
                     ~ring_unit r' (ring_sub r' x (h a)))
        ==> ~(d = 0) /\ free_basis (r,r') h d (\j. ring_pow r' t' j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ ~ring_unit r t /\ (t':B) IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier r'`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `nn = {ring_sum r' {j | j < d}
            (\j. ring_mul r' ((h:A->B)(c j)) (ring_pow r' t' j)) |
          c | !j. j < d ==> c j IN ring_carrier r}` THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN nn
          ==> ring_mul r' ((h:A->B) a) x IN nn`
  (LABEL_TAC "sc") THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `c:num->A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `\j. ring_mul r a ((c:num->A) j)` THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `r':B ring`; `{j:num | j < d}`; `a:A`;
      `c:num->A`; `\j. ring_pow r' (t':B) j`] EXTENSION_LINCOMB_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nn:B->bool) SUBSET ring_carrier r'` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (ring_additive_group r',(\a x. ring_mul r' ((h:A->B) a) x))
              (nn:B->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN `(ring_0 r':B) IN nn` ASSUME_TAC THENL
     [SUBGOAL_THEN `?w:B. w IN nn` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "nn" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
        EXISTS_TAC `(\j. ring_0 r):num->A` THEN
        REWRITE_TAC[RING_0; EXISTS_REFL];
        ALL_TAC] THEN
      USE_THEN "sc" (MP_TAC o SPECL [`ring_0 r:A`; `w:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier r'` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "sc" (MP_TAC o SPECL [`ring_neg r (ring_1 r):A`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th; RING_1;
                     MATCH_MP RING_HOMOMORPHISM_1 th;
                     RING_MUL_LNEG; RING_MUL_LID]);
      EXPAND_TAC "nn" THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `c:num->A` THEN DISCH_TAC THEN
      X_GEN_TAC `c':num->A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `\j. ring_add r ((c:num->A) j) (c' j)` THEN
      ASM_SIMP_TAC[RING_ADD] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`h:A->B`; `r:A ring`; `r':B ring`; `{j:num | j < d}`; `c:num->A`;
        `c':num->A`; `\j. ring_pow r' (t':B) j`] EXTENSION_LINCOMB_ADD) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `nn = ring_carrier(r':B ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_additive_group(r':B ring)`;
      `\a x. ring_mul r' ((h:A->B) a) x`; `ring_carrier(r':B ring)`;
      `nn:B->bool`; `t:A`] MODULE_NAKAYAMA_JACOBSON) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
    REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_CARRIER) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      MP_TAC(ISPEC `ring_additive_group(r':B ring)`
        SUBGROUP_GENERATED_GROUP_CARRIER) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC
       `finitely_generated_module r (algebra_module (r,r') (h:A->B))` THEN
      REWRITE_TAC[algebra_module];
      FIRST_ASSUM(MP_TAC o MATCH_MP JACOBSON_RADICAL_LOCAL_RING o
        CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [DVR] o
        check (fun th -> concl th = `DVR(r:A ring)`)) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `t':B`; `d:num`;
                     `x:B`] DVR_UNIFORMIZER_EXPANSION) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:num->A`; `z:B`] THEN STRIP_TAC THEN
      UNDISCH_TAC `ring_associates r' ((h:A->B) t) (ring_pow r' t' d)` THEN
      REWRITE_TAC[ring_associates; ring_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC o
        CONJUNCT2 o CONJUNCT2 o CONJUNCT1) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sum r' {j | j < d}
          (\j. ring_mul r' ((h:A->B)(c j)) (ring_pow r' t' j))`;
        `ring_mul r' w z:B`] THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
       [EXPAND_TAC "nn" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `c:num->A` THEN ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[free_basis] THEN ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      UNDISCH_TAC `(x:B) IN ring_carrier r'` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "nn" THEN
      REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
      MATCH_MP_TAC DVR_UNIFORMIZER_POWERS_INDEPENDENT THEN
      MAP_EVERY EXISTS_TAC [`r':B ring`; `h:A->B`; `t:A`; `t':B`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[free_basis] THEN DISCH_THEN(MP_TAC o
      SPEC `ring_1 r':B` o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[RING_1] THEN DISCH_THEN(X_CHOOSE_THEN `c:num->A` MP_TAC) THEN
    ASM_CASES_TAC `d = 0` THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT] THEN
    UNDISCH_TAC `DVR(r':B ring)` THEN
    MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; integral_domain]]);;

(* The same with the degree found: for h one-to-one, h t is a unit times a   *)
(* power of t'.                                                              *)

let DVR_UNIFORMIZER_POWERS_FREE_BASIS_EXISTS = prove
 (`!(r:A ring) (r':B ring) (h:A->B) t t'.
        DVR r /\ DVR r' /\ finite_algebra (r,r') h /\
        ring_monomorphism (r,r') h /\
        ring_irreducible r t /\ ring_irreducible r' t' /\
        (!x. x IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\
                     ~ring_unit r' (ring_sub r' x (h a)))
        ==> ?d. ~(d = 0) /\
                ring_associates r' (h t) (ring_pow r' t' d) /\
                free_basis (r,r') h d (\j. ring_pow r' t' j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(r':B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ ~(t = ring_0 r) /\ (t':B) IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) t IN ring_carrier r' /\ ~(h t = ring_0 r')`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [ring_monomorphism]) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
       [GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(t:A = ring_0 r)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r':B ring`; `t':B`; `(h:A->B) t`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `u:B`] THEN STRIP_TAC THEN
  EXISTS_TAC `d:num` THEN
  SUBGOAL_THEN `ring_associates r' ((h:A->B) t) (ring_pow r' t' d)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[RING_ASSOCIATES_SYM] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES; RING_POW] THEN
    EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DVR_UNIFORMIZER_POWERS_FREE_BASIS THEN
  EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The relation of t'^d is of Eisenstein's kind: t divides all coefficients  *)
(* b j, and b 0 is a unit times t (if t^2 divided b 0, the relation would    *)
(* make t'^(d+1) divide t'^d).                                               *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIFORMIZER_POWERS_EISENSTEIN = prove
 (`!(r:A ring) (r':B ring) (h:A->B) t t' d b.
        DVR r /\ DVR r' /\ ring_homomorphism (r,r') h /\
        ring_irreducible r t /\ ring_irreducible r' t' /\
        ring_associates r' (h t) (ring_pow r' t' d) /\
        (!j. j < d ==> b j IN ring_carrier r) /\
        ring_pow r' t' d =
        ring_sum r' {j | j < d}
                 (\j. ring_mul r' (h(b j)) (ring_pow r' t' j))
        ==> ~(d = 0) /\ (!j. j < d ==> ring_divides r t (b j)) /\
            ring_associates r (b 0) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel" o SYM)))))))) THEN
  SUBGOAL_THEN `integral_domain(r:A ring) /\ integral_domain(r':B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ (t':B) IN ring_carrier r' /\
    ~(t' = ring_0 r') /\ ~ring_unit r' t'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier r'`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "rel" MP_TAC THEN
    REWRITE_TAC[ring_pow; RING_SUM_CLAUSES_NUMSEG_LT] THEN
    UNDISCH_TAC `integral_domain(r':B ring)` THEN
    REWRITE_TAC[integral_domain] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < d ==> ring_divides r t ((b:num->A) j)`
  (LABEL_TAC "dv") THENL
   [MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `t:A`; `t':B`;
                   `d:num`; `d:num`; `b:num->A`]
        DVR_UNIFORMIZER_POWERS_DIVIDES) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a. ring_divides r t a
        ==> ring_divides r' (ring_pow r' t' d) ((h:A->B) a)`
  (LABEL_TAC "low") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC RING_DIVIDES_TRANS `(h:A->B) t` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_associates];
      ASM_SMT_TAC[RING_DIVIDES_HOMOMORPHIC_IMAGE]];
    ALL_TAC] THEN
  USE_THEN "dv" (MP_TAC o SPEC `0`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_unit r (a0:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_divides r' (ring_mul r' (ring_pow r' t' d) t')
                      (ring_mul r' (ring_pow r' (t':B) d) (ring_1 r'))`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID; RING_POW] THEN
      USE_THEN "rel" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MP_TAC(ISPECL
       [`r':B ring`;
        `ideal_generated r' {ring_mul r' (ring_pow r' t' d) (t':B)}`;
        `{j:num | j < d}`;
        `\j. ring_mul r' ((h:A->B)(b j)) (ring_pow r' t' j)`]
       IN_RING_IDEAL_SUM) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SING_EQ;
                   RING_POW; RING_MUL] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `j = 0` THENL
       [ASM_REWRITE_TAC[ring_pow] THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL_RID;
                       RING_MUL]) THEN
        MATCH_MP_TAC RING_DIVIDES_MUL2 THEN CONJ_TAC THENL
         [USE_THEN "low" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[RING_DIVIDES_REFL];
          TRANS_TAC RING_DIVIDES_TRANS `ring_pow r' (t':B) d` THEN
          CONJ_TAC THENL
           [MP_TAC(ISPECL [`r':B ring`; `t':B`; `1`; `d:num`]
              RING_DIVIDES_POW_LE) THEN
            ASM_SIMP_TAC[RING_POW_1; LE_1];
            USE_THEN "low" MATCH_MP_TAC THEN
            MATCH_MP_TAC DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE THEN
            ASM_REWRITE_TAC[]]];
        MATCH_MP_TAC RING_DIVIDES_MUL2 THEN CONJ_TAC THENL
         [USE_THEN "low" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          MP_TAC(ISPECL [`r':B ring`; `t':B`; `1`; `j:num`]
            RING_DIVIDES_POW_LE) THEN
          ASM_SIMP_TAC[RING_POW_1; LE_1]]];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW; RING_1;
                   INTEGRAL_DOMAIN_POW_EQ_0; GSYM RING_UNIT_DIVIDES]];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[RING_ASSOCIATES_SYM] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The extension of homomorphisms for discrete valuation rings.              *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIFORMIZER_POWERS_ALGEBRA_HOMOMORPHISM = prove
 (`!(r:A ring) (r':B ring) (s:C ring) (h:A->B) (f:A->C) t t' d b y.
        DVR r /\ DVR r' /\ finite_algebra (r,r') h /\
        ring_irreducible r t /\ ring_irreducible r' t' /\
        ring_associates r' (h t) (ring_pow r' t' d) /\
        (!x. x IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\
                     ~ring_unit r' (ring_sub r' x (h a))) /\
        ring_homomorphism (r,s) f /\ y IN ring_carrier s /\
        (!j. j < d ==> b j IN ring_carrier r) /\
        ring_pow r' t' d =
        ring_sum r' {j | j < d}
                 (\j. ring_mul r' (h(b j)) (ring_pow r' t' j)) /\
        ring_pow s y d =
        ring_sum s {j | j < d} (\j. ring_mul s (f(b j)) (ring_pow s y j))
        ==> ?g. algebra_homomorphism (r,r',s) (h,f) g /\ g t' = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `t:A`; `t':B`; `d:num`]
    DVR_UNIFORMIZER_POWERS_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FREE_BASIS_POWERS_ALGEBRA_HOMOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `b:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[finite_algebra; ring_irreducible]);;

the_interface := dvr_uniformizer_basis_saved_interface;;
type_invention_error := dvr_uniformizer_basis_saved_tie;;
