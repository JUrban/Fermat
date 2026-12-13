(* ========================================================================= *)
(* The norm at a split place of a finite extension of a discrete valuation   *)
(* ring.                                                                     *)
(*                                                                           *)
(* Let h : k -> l be a finite extension of fields, v a valuation subring of  *)
(* k that is a DVR with a generator p of its maximal ideal, and B the        *)
(* integral closure of v in l, assumed finite over v (it is, when l is       *)
(* separable over k). A valuation subring w1 of l over v is SPLIT when       *)
(* w1 = h(v) + h(p) w1: its residue field is that of v and h(p) generates    *)
(* its maximal ideal (e = f = 1).                                            *)
(*                                                                           *)
(* VALUATION_SUBRING_NORM_SPLIT_PLACE: if x = h(a) modulo h(p) w1 with a in  *)
(* v, and x = 1 modulo h(p) w at every other valuation subring w of l over   *)
(* v, then the norm of x is a modulo p v. For l = k it says that the norm    *)
(* of x is x (VALUATION_SUBRING_NORM_SPLIT_PLACE_SELF).                      *)
(*                                                                           *)
(* The proof takes no factorization of p in B and no residue degrees. An     *)
(* element e of B that is 1 modulo h(p) w1 and 0 modulo h(p) w at the other  *)
(* w (VALUATION_SUBRING_SPLIT_PLACE_IDEMPOTENT: a power of an element of the *)
(* approximation theorem) has e y = h(lam y) e modulo h(p) B for every y of  *)
(* B, where lam y in v is the residue of y at w1. So in a free basis of B    *)
(* over v the matrix of the multiplication by x is, modulo p, the identity   *)
(* plus the matrix (a - 1) u_t lam_i of rank one, u the coordinates of e,    *)
(* and its determinant is 1 + (a - 1) sum_i lam_i u_i = a modulo p           *)
(* (ALGEBRA_NORM_RANK_ONE_CONGRUENCE, by the Weinstein-Aronszajn identity    *)
(* RING_DET_WEINSTEIN_ARONSZAJN of Library/ring_det.ml).                     *)
(*                                                                           *)
(* The maximal ideal of a valuation subring w of l is written in place, as   *)
(* FLT/valuation_finite.ml does: {x | x IN w /\ (x = ring_0 l \/             *)
(* ~(ring_inv l x IN w))}. The texts are read under prioritize_num with      *)
(* type_invention_error on; the interface is restored at the end.            *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let mg_valnorm_split_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/valuation_finite.ml";;
type_invention_error := mg_valnorm_split_saved_tie;;

let mg_valnorm_split_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The norm of an element that is, in a free basis and modulo p, the         *)
(* identity plus a multiple of an element e with e g_i = h(lam_i) e.         *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_NORM_RANK_ONE_CONGRUENCE = prove
 (`!(h:A->B) r s n g p e lam x a.
        ring_homomorphism(r,s) h /\ free_basis (r,s) h n g /\
        p IN ring_carrier r /\ e IN ring_carrier s /\ x IN ring_carrier s /\
        a IN ring_carrier r /\
        (!i. i < n ==> lam i IN ring_carrier r) /\
        (!i. i < n
             ==> ?y. y IN ring_carrier s /\
                     ring_mul s e (g i) =
                     ring_add s (ring_mul s (h(lam i)) e)
                                (ring_mul s (h p) y)) /\
        (?y. y IN ring_carrier s /\
             x = ring_add s
                   (ring_add s (ring_1 s)
                      (ring_mul s (h(ring_sub r a (ring_1 r))) e))
                   (ring_mul s (h p) y)) /\
        (?c. c IN ring_carrier r /\
             ring_sum r {i | i < n}
               (\i. ring_mul r (lam i) (basis_coordinates (r,s) h n g e i)) =
             ring_add r (ring_1 r) (ring_mul r p c))
        ==> ?b. b IN ring_carrier r /\
                algebra_norm (r,s) h x = ring_add r a (ring_mul r p b)`,
  let lemma1 = prove
   (`!r d a1 l u p c1 c2:A.
        d IN ring_carrier r /\ a1 IN ring_carrier r /\ l IN ring_carrier r /\
        u IN ring_carrier r /\ p IN ring_carrier r /\
        c1 IN ring_carrier r /\ c2 IN ring_carrier r
        ==> ring_add r
             (ring_add r d
               (ring_mul r a1
                 (ring_add r (ring_mul r l u) (ring_mul r p c1))))
             (ring_mul r p c2) =
            ring_add r
             (ring_add r d (ring_mul r (ring_mul r a1 u) l))
             (ring_mul r p (ring_add r (ring_mul r a1 c1) c2))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!r a a1 p c0 d1 nx s0:A.
        a IN ring_carrier r /\ a1 IN ring_carrier r /\ p IN ring_carrier r /\
        c0 IN ring_carrier r /\ d1 IN ring_carrier r /\
        nx IN ring_carrier r /\ s0 IN ring_carrier r /\
        a1 = ring_sub r a (ring_1 r) /\
        s0 = ring_mul r a1 (ring_add r (ring_1 r) (ring_mul r p c0)) /\
        ring_sub r nx (ring_add r (ring_1 r) s0) = ring_mul r p d1
        ==> nx = ring_add r a
                  (ring_mul r p (ring_add r d1 (ring_mul r a1 c0)))`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemma4 = prove
   (`!r f m:A.
        f IN ring_carrier r /\ m IN ring_carrier r
        ==> ring_sub r (ring_add r f m) f = m`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma3 = prove
   (`!r l a1 u:A.
        l IN ring_carrier r /\ a1 IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_mul r l (ring_mul r a1 u) = ring_mul r a1 (ring_mul r l u)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; ""; ""; "E"; "X"; "T"] (CONJUNCTS th))) THEN
  REMOVE_THEN "X" (X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "T" (X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "E" (MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `yy:num->B` (LABEL_TAC "E")) THEN
  SUBGOAL_THEN
   `ring_sub r a (ring_1 r):A IN ring_carrier r /\
    (!i. basis_coordinates (r,s) (h:A->B) n g e i IN ring_carrier r) /\
    (!z. z IN ring_carrier r ==> (h:A->B) z IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  ABBREV_TAC `u = basis_coordinates (r,s) (h:A->B) n g e` THEN
  ABBREV_TAC `a1:A = ring_sub r a (ring_1 r)` THEN
  SUBGOAL_THEN
   `!t i. t < n /\ i < n
          ==> ?d. d IN ring_carrier r /\
                  mul_matrix (r,s) (h:A->B) n g x t i =
                  ring_add r
                   (ring_add r (if t = i then ring_1 r else ring_0 r)
                     (ring_mul r (ring_mul r a1 (u t)) (lam i)))
                   (ring_mul r p d)`
  (LABEL_TAC "M") THENL
   [MAP_EVERY X_GEN_TAC [`t:num`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "E" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `i < (n:num)`))) THEN
    EXISTS_TAC
     `ring_add r
       (ring_mul r a1 (basis_coordinates (r,s) (h:A->B) n g (yy (i:num)) t))
       (mul_matrix (r,s) h n g y0 t i)` THEN
    SUBGOAL_THEN
     `basis_coordinates (r,s) (h:A->B) n g (yy (i:num)) t IN ring_carrier r /\
      mul_matrix (r,s) h n g y0 t i IN ring_carrier r /\
      (if t = i then ring_1 r else ring_0 r:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MUL_MATRIX_IN_CARRIER THEN ASM_REWRITE_TAC[];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) (lam (i:num)) IN ring_carrier s /\ h p IN ring_carrier s /\
      h a1 IN ring_carrier s /\ (lam:num->A) i IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `mul_matrix (r,s) (h:A->B) n g e t i =
      ring_add r (ring_mul r (lam i) (u t))
                 (ring_mul r p (basis_coordinates (r,s) h n g (yy i) t))`
    ASSUME_TAC THENL
     [REWRITE_TAC[mul_matrix] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[BASIS_COORDINATES_ADD; BASIS_COORDINATES_LMUL; RING_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
    SUBGOAL_THEN
     `ring_mul s ((h:A->B) a1) e IN ring_carrier s /\
      ring_mul s (h p) y0 IN ring_carrier s /\
      ring_add s (ring_1 s) (ring_mul s (h a1) e) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[MUL_MATRIX_ADD; MUL_MATRIX_1; MUL_MATRIX_LMUL; RING_1] THEN
    MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
  ABBREV_TAC
   `F0 = \t i:num. ring_add r (if t = i then ring_1 r else ring_0 r)
                    (ring_mul r (ring_mul r a1 ((u:num->A) t)) (lam i))` THEN
  SUBGOAL_THEN
   `ring_det r {i:num | i < n} (F0:num->num->A) =
    ring_add r (ring_1 r)
     (ring_mul r a1 (ring_add r (ring_1 r) (ring_mul r p c0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `{i:num | i < n}`; `{0}`;
      `\(t:num) (j:num). ring_mul r a1 ((u:num->A) t)`;
      `\(j:num) (i:num). (lam:num->A) i`]
     RING_DET_WEINSTEIN_ARONSZAJN) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; FINITE_SING; IN_ELIM_THM; IN_SING] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `a = a' /\ b = b' ==> a' = b' ==> a = (b:A)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXPAND_TAC "F0" THEN REWRITE_TAC[RING_SUM_SING] THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_SING o rand o snd) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [SIMP_TAC[RING_ADD; RING_1; RING_SUM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ring_add r (ring_1 r) (ring_mul r p c0):A`)) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemma3 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ideal_generated r {p:A}`; `{i:num | i < n}`;
    `mul_matrix (r,s) (h:A->B) n g x`; `F0:num->num->A`]
   RING_DET_CONGRUENCE) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:num`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "M" (fun th -> X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC
     (MATCH_MP th (CONJ (ASSUME `t < (n:num)`) (ASSUME `i < (n:num)`)))) THEN
    SUBGOAL_THEN `(F0:num->num->A) t i IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "F0" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[RING_MUL] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `mul_matrix (r,s) (h:A->B) n g x t i =
      ring_add r (F0 t i) (ring_mul r p d)`
    SUBST1_TAC THENL
     [EXPAND_TAC "F0" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[lemma4; RING_ADD; RING_MUL] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  EXISTS_TAC `ring_add r d1 (ring_mul r a1 c0):A` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `n:num`; `g:num->B`;
                 `x:B`] ALGEBRA_NORM_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC lemma2 THEN
  EXISTS_TAC `ring_mul r a1 (ring_add r (ring_1 r) (ring_mul r p c0)):A` THEN
  ASM_SIMP_TAC[RING_DET; RING_ADD; RING_MUL; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Elements divisible by h(p) in every valuation subring over v, and powers  *)
(* of nonunits.                                                              *)
(* ------------------------------------------------------------------------- *)

(* An element that is h(p) z with z in w, at every valuation subring w of l  *)
(* over v, is h(p) times an element integral over v.                         *)
let VALUATION_SUBRING_OVER_DIVIDE = prove
 (`!(h:A->B) k l v p y.
        field_extension(k,l) h /\ valuation_subring k v /\
        p IN ring_carrier k /\ ~(p = ring_0 k) /\ y IN ring_carrier l /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
             ==> ?z. z IN w /\ y = ring_mul l (h p) z)
        ==> ?z. integral_element (subring_generated k v,l) h z /\
                y = ring_mul l (h p) z`,
  let lemma1 = prove
   (`!l a z:B.
        field l /\ a IN ring_carrier l /\ z IN ring_carrier l /\
        ~(a = ring_0 l)
        ==> ring_div l (ring_mul l a z) a = z`,
    FIELD_TAC)
  and lemma2 = prove
   (`!l a y:B.
        field l /\ a IN ring_carrier l /\ y IN ring_carrier l /\
        ~(a = ring_0 l)
        ==> y = ring_mul l a (ring_div l y a)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "W"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier l /\ ~(h p = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div l y ((h:A->B) p)` THEN
  CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                 `ring_div l y ((h:A->B) p)`]
    VALUATION_SUBRING_INTEGRAL_EXTENSIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_DIV] THEN X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  USE_THEN "W" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ASM_SIMP_TAC[lemma1]]);;

(* A positive power of a nonunit of a valuation subring w of l over v is     *)
(* divisible by h(p) in w, when every nonunit of v is a multiple of p.       *)
let VALUATION_SUBRING_OVER_NONUNIT_POWER = prove
 (`!(h:A->B) k l v p w m.
        algebraic_extension(k,l) h /\ valuation_subring k v /\ p IN v /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        valuation_subring l w /\
        (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v)) /\
        m IN w /\ (m = ring_0 l \/ ~(ring_inv l m IN w))
        ==> ?N z. ~(N = 0) /\ z IN w /\
                  ring_pow l m N = ring_mul l (h p) z`,
  let lemma1 = prove
   (`!l m t hc U:B.
        field l /\ m IN ring_carrier l /\ t IN ring_carrier l /\
        hc IN ring_carrier l /\ U IN ring_carrier l /\
        ~(m = ring_0 l) /\ ~(t = ring_0 l) /\ ~(hc = ring_0 l) /\
        ~(U = ring_0 l) /\ U = ring_div l (ring_mul l m t) hc
        ==> ring_inv l m =
            ring_mul l t (ring_mul l (ring_inv l hc) (ring_inv l U)) /\
            hc = ring_mul l (ring_mul l m t) (ring_inv l U) /\
            ring_mul l m t = ring_mul l hc U`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; "P"; ""; "O"; ""; "NU"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN w ==> x IN ring_carrier l) /\
    (!x:A. x IN v ==> x IN ring_carrier k) /\
    (!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ (h:A->B) p IN ring_carrier l /\
    (m:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `m:B = ring_0 l` THENL
   [MAP_EVERY EXISTS_TAC [`1`; `ring_0 l:B`] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_0; RING_MUL_RZERO; IN_SUBRING_0] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REMOVE_THEN "NU" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:B->bool`; `m:B`]
    VALUATION_SUBRING_ALGEBRAIC_POWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?n'. n = SUC n'` (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC)
  THENL [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (m:B) n' IN w /\ ring_pow l m n' IN ring_carrier l /\
    ~(ring_pow l m n' = ring_0 l) /\ (h:A->B) c IN ring_carrier l /\
    ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; RING_POW; FIELD_POW_EQ_0] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `U = ring_div l (ring_pow l m (SUC n')) ((h:A->B) c)` THEN
  SUBGOAL_THEN
   `(U:B) IN w /\ ~(U = ring_0 l) /\ ring_inv l U IN w /\
    U IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `U:B`]
      RING_UNIT_SUBRING_OF_FIELD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `t = ring_pow l (m:B) n'` THEN
  MP_TAC(ISPECL [`l:B ring`; `m:B`; `t:B`; `(h:A->B) c`; `U:B`] lemma1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["U"; "t"] THEN
    REWRITE_TAC[ring_pow];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let th1 = CONJUNCT1 th and th2 = CONJUNCT1(CONJUNCT2 th)
    and th3 = CONJUNCT2(CONJUNCT2 th) in
    SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [th2] THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
      ALL_TAC] THEN
    USE_THEN "O" (fun th -> ASSUME_TAC(EQ_MP
      (MATCH_MP th (ASSUME `(c:A) IN ring_carrier k`))
      (ASSUME `(h:A->B) c IN w`))) THEN
    ASM_CASES_TAC `ring_inv k (c:A) IN v` THENL
     [SUBGOAL_THEN `ring_inv l ((h:A->B) c) IN w` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          FIELD_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
          (ASSUME `(c:A) IN ring_carrier k`))]) THEN
        USE_THEN "O" (fun th -> REWRITE_TAC[MATCH_MP th
          (MATCH_MP (ISPECL [`k:A ring`; `c:A`] RING_INV)
                    (ASSUME `(c:A) IN ring_carrier k`))]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `~(ring_inv l (m:B) IN w)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      GEN_REWRITE_TAC LAND_CONV [th1] THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
      ALL_TAC] THEN
    USE_THEN "P" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k /\ (h:A->B) d IN w`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      USE_THEN "O" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(d:A) IN ring_carrier k`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`SUC n'`; `ring_mul l ((h:A->B) d) U`] THEN
    ASM_SIMP_TAC[NOT_SUC; IN_SUBRING_MUL] THEN
    REWRITE_TAC[ring_pow] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[th3] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_MUL_ASSOC]));;

(* ------------------------------------------------------------------------- *)
(* Split places: w1 = h(v) + h(p) w1.                                        *)
(* ------------------------------------------------------------------------- *)

(* At a split place every nonunit is a multiple of h(p).                     *)
let VALUATION_SUBRING_SPLIT_PLACE_NONUNITS = prove
 (`!(h:A->B) k l v p w1 m.
        field_extension(k,l) h /\ valuation_subring k v /\ p IN v /\
        ~(ring_inv k p IN v) /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        valuation_subring l w1 /\
        (!c. c IN ring_carrier k ==> (h c IN w1 <=> c IN v)) /\
        (!z. z IN w1
             ==> ?z0 z1. z0 IN v /\ z1 IN w1 /\
                         z = ring_add l (h z0) (ring_mul l (h p) z1)) /\
        m IN w1 /\ (m = ring_0 l \/ ~(ring_inv l m IN w1))
        ==> ?z. z IN w1 /\ m = ring_mul l (h p) z`,
  let lemmaR = prove
   (`!l a b:B.
        a IN ring_carrier l /\ b IN ring_carrier l
        ==> ring_sub l (ring_add l a b) b = a`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; "PN"; "P"; ""; "O"; "S"; ""; "NU"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(w1:B->bool) subring_of l /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN w1 ==> x IN ring_carrier l) /\
    (!x:A. x IN v ==> x IN ring_carrier k) /\
    (!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN v
          ==> (h:A->B) c IN w1 /\
              (ring_inv l (h c) IN w1 <=> ring_inv k c IN v)`
  (LABEL_TAC "I") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(c:A) IN ring_carrier k`))]) THEN
    USE_THEN "O" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(c:A) IN ring_carrier k`);
      MATCH_MP th (MATCH_MP (ISPECL [`k:A ring`; `c:A`] RING_INV)
                            (ASSUME `(c:A) IN ring_carrier k`))]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `MM = {x:B | x IN w1 /\ (x = ring_0 l \/ ~(ring_inv l x IN w1))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w1) (MM:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w1:B->bool`; `MM:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN MM <=>
          x IN w1 /\ (x = ring_0 l \/ ~(ring_inv l x IN w1))`
  (LABEL_TAC "MMdef") THENL
   [EXPAND_TAC "MM" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN MM /\ (m:B) IN MM` STRIP_ASSUME_TAC THENL
   [USE_THEN "MMdef" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "I" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(p:A) IN v`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "S" (MP_TAC o SPEC `m:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` (X_CHOOSE_THEN `z1:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "meq" o SYM))))) THEN
  SUBGOAL_THEN
   `(z0:A) IN ring_carrier k /\ (h:A->B) z0 IN ring_carrier l /\
    (z1:B) IN ring_carrier l /\ (h:A->B) p IN ring_carrier l /\
    (p:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) z0 IN MM` MP_TAC THENL
   [SUBGOAL_THEN
     `(h:A->B) z0 = ring_sub l m (ring_mul l (h p) z1)` SUBST1_TAC
    THENL
     [USE_THEN "meq" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC lemmaR THEN ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "MMdef" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "I" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(z0:A) IN v`)]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?d:A. d IN v /\ z0 = ring_mul k p d`
  (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THENL
   [ASM_CASES_TAC `ring_inv k (z0:A) IN v` THENL
     [EXISTS_TAC `ring_0 k:A` THEN
      ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
      USE_THEN "P" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:A) IN ring_carrier k /\ (h:A->B) d IN w1 /\
    (h:A->B) d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "I" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(d:A) IN v`)]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add l ((h:A->B) d) z1` THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
  REMOVE_THEN "meq" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_ADD_LDISTRIB]);;

(* An element that is 1 modulo h(p) at a split place w1 and 0 modulo h(p) at *)
(* every other valuation subring of l over v: a power of an element of the  *)
(* approximation theorem.                                                    *)
let VALUATION_SUBRING_SPLIT_PLACE_IDEMPOTENT = prove
 (`!(h:A->B) k l v p w1.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h /\
        p IN v /\ ~(ring_inv k p IN v) /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        valuation_subring l w1 /\
        (!c. c IN ring_carrier k ==> (h c IN w1 <=> c IN v)) /\
        (!z. z IN w1
             ==> ?z0 z1. z0 IN v /\ z1 IN w1 /\
                         z = ring_add l (h z0) (ring_mul l (h p) z1))
        ==> ?e. e IN ring_carrier l /\
                (?z. z IN w1 /\
                     e = ring_add l (ring_1 l) (ring_mul l (h p) z)) /\
                (!w. valuation_subring l w /\
                     (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v)) /\
                     ~(w = w1)
                     ==> ?z. z IN w /\ e = ring_mul l (h p) z)`,
  let lemmaS = prove
   (`!l e:B. e IN ring_carrier l
             ==> e = ring_add l (ring_1 l) (ring_sub l e (ring_1 l))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemmaP = prove
   (`!l hp z z':B.
        hp IN ring_carrier l /\ z IN ring_carrier l /\ z' IN ring_carrier l
        ==> ring_mul l (ring_add l (ring_1 l) (ring_mul l hp z))
                       (ring_add l (ring_1 l) (ring_mul l hp z')) =
            ring_add l (ring_1 l)
             (ring_mul l hp
               (ring_add l z
                 (ring_add l z' (ring_mul l (ring_mul l hp z) z'))))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "PN"; "P"; ""; "O1"; "S"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(w1:B->bool) subring_of l /\ (p:A) IN ring_carrier k /\
    (h:A->B) p IN ring_carrier l /\ h p IN w1 /\
    (!x:B. x IN w1 ==> x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `(a /\ b) /\ (a /\ b ==> c /\ d /\ e) ==> a /\ b /\ c /\ d /\ e`) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
      STRIP_TAC] THEN
    USE_THEN "O1" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(p:A) IN ring_carrier k`)]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBRING_OF_IMP_SUBSET;
                  SUBSET];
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
  DISCH_THEN(X_CHOOSE_THEN `e0:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "AP"))) THEN
  SUBGOAL_THEN
   `?z:B. z IN w1 /\
          ring_add l (ring_1 l) (ring_mul l ((h:A->B) p) z) = e0`
  (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")))
  THENL
   [USE_THEN "AP" (MP_TAC o SPEC `w1:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                   `w1:B->bool`; `ring_sub l e0 (ring_1 l):B`]
      VALUATION_SUBRING_SPLIT_PLACE_NONUNITS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC lemmaS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->bool.
        w IN W /\ ~(w = w1)
        ==> ?N z. ~(N = 0) /\ z IN w /\
                  ring_pow l e0 N = ring_mul l ((h:A->B) p) z`
  MP_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN
    USE_THEN "Wdef" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_OVER_NONUNIT_POWER THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "AP" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `NN:(B->bool)->num`
   (X_CHOOSE_THEN `zz:(B->bool)->B` (LABEL_TAC "NN"))) THEN
  EXISTS_TAC `ring_pow l (e0:B) (nsum (W DELETE (w1:B->bool)) NN)` THEN
  ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
   [REMOVE_THEN "e1" (SUBST1_TAC o SYM) THEN
    SPEC_TAC(`nsum (W DELETE (w1:B->bool)) NN`,`E:num`) THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    INDUCT_TAC THENL
     [EXISTS_TAC `ring_0 l:B` THEN REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
      FIRST_X_ASSUM(X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `ring_add l z
         (ring_add l z' (ring_mul l (ring_mul l ((h:A->B) p) z) z')):B` THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
      REWRITE_TAC[ring_pow] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemmaP THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(w:B->bool) IN W /\ w IN W DELETE w1 /\ w subring_of l /\
    (e0:B) IN w`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "Wdef" (fun th -> REWRITE_TAC[th; IN_DELETE]) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    USE_THEN "AP" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "NN" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `z2 = (zz:(B->bool)->B) w` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`NN:(B->bool)->num`; `W DELETE (w1:B->bool)`; `w:B->bool`]
    NSUM_DELETE) THEN
  ASM_SIMP_TAC[FINITE_DELETE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  ABBREV_TAC
   `R = ring_pow l (e0:B) (nsum ((W DELETE w1) DELETE (w:B->bool)) NN)` THEN
  SUBGOAL_THEN
   `(R:B) IN w /\ R IN ring_carrier l /\ (z2:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SMT_TAC[IN_SUBRING_POW; SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul l z2 R:B` THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The norm at a split place.                                                *)
(* ------------------------------------------------------------------------- *)

(* The integral closure B of v in l has a free basis over v of size [l:k],   *)
(* and on B the norm of l over k is the norm of B over v.                    *)
let VALUATION_SUBRING_INTEGRAL_CLOSURE_NORM = prove
 (`!(h:A->B) k l v.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h
        ==> ?g. free_basis
                 (subring_generated k v,
                  subring_generated l
                   {x | integral_element (subring_generated k v,l) h x})
                 h (extension_degree(k,l) h) g /\
                (!x. integral_element (subring_generated k v,l) h x
                     ==> algebra_norm (k,l) h x =
                         algebra_norm
                          (subring_generated k v,
                           subring_generated l
                            {x | integral_element
                                  (subring_generated k v,l) h x}) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:num->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (subring_generated k v,l) (h:A->B) x}
    subring_of l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Bc = {x | integral_element (subring_generated k v,l) (h:A->B) x}` THEN
  MP_TAC(ISPECL
   [`h:A->B`; `h:A->B`; `I:A->A`; `I:B->B`;
    `subring_generated k (v:A->bool)`; `subring_generated l (Bc:B->bool)`;
    `k:A ring`; `l:B ring`; `extension_degree (k,l) (h:A->B)`; `g:num->B`;
    `x:B`] ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM; I_O_ID] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[finite_algebra];
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      REWRITE_TAC[RING_HOMOMORPHISM_I];
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      REWRITE_TAC[RING_HOMOMORPHISM_I];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      EXPAND_TAC "Bc" THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REFL_TAC]);;

(* The coordinates u of e in a free basis g of B over v, where e is 1 modulo *)
(* h(p) at a place w1 over v and g_i = h(lam_i) modulo h(p) there: the sum   *)
(* of the lam_i u_i is 1 modulo p.                                           *)
let VALUATION_SUBRING_SPLIT_PLACE_COORDINATES = prove
 (`!(h:A->B) k l v p w1 n g e lam zg ze.
        field_extension(k,l) h /\ valuation_subring k v /\
        p IN v /\ ~(p = ring_0 k) /\
        valuation_subring l w1 /\
        (!c. c IN ring_carrier k ==> (h c IN w1 <=> c IN v)) /\
        free_basis
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h n g /\
        integral_element (subring_generated k v,l) h e /\
        ze IN w1 /\ e = ring_add l (ring_1 l) (ring_mul l (h p) ze) /\
        (!i. i < n
             ==> lam i IN v /\ zg i IN w1 /\
                 g i = ring_add l (h(lam i)) (ring_mul l (h p) (zg i)))
        ==> ?c. c IN v /\
                ring_sum k {i | i < n}
                 (\i. ring_mul k (lam i)
                       (basis_coordinates
                         (subring_generated k v,
                          subring_generated l
                           {x | integral_element
                                 (subring_generated k v,l) h x})
                         h n g e i)) =
                ring_add k (ring_1 k) (ring_mul k p c)`,
  let lemmaT = prove
   (`!l a b c d:B.
        a IN ring_carrier l /\ b IN ring_carrier l /\ c IN ring_carrier l /\
        d IN ring_carrier l
        ==> ring_mul l a (ring_add l b (ring_mul l c d)) =
            ring_add l (ring_mul l b a) (ring_mul l c (ring_mul l a d))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemmaF = prove
   (`!l hp hc hs ze Z:B.
        field l /\ hp IN ring_carrier l /\ hc IN ring_carrier l /\
        hs IN ring_carrier l /\ ze IN ring_carrier l /\
        Z IN ring_carrier l /\ ~(hp = ring_0 l) /\
        ring_mul l hp hc = ring_sub l hs (ring_1 l) /\
        ring_add l hs (ring_mul l hp Z) =
        ring_add l (ring_1 l) (ring_mul l hp ze)
        ==> hc = ring_sub l ze Z`,
    FIELD_TAC)
  and lemmaK = prove
   (`!k p s:A.
        field k /\ p IN ring_carrier k /\ s IN ring_carrier k /\
        ~(p = ring_0 k)
        ==> ring_mul k p (ring_div k (ring_sub k s (ring_1 k)) p) =
            ring_sub k s (ring_1 k) /\
            s = ring_add k (ring_1 k)
                 (ring_mul k p (ring_div k (ring_sub k s (ring_1 k)) p))`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "O1"; ""; ""; ""; "e1"; "G"] (CONJUNCTS th))) THEN
  REMOVE_THEN "e1" (LABEL_TAC "e1" o SYM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w1:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (subring_generated k v,l) (h:A->B) x}
    subring_of l /\
    (!a. a IN v
         ==> integral_element (subring_generated k v,l) (h:A->B) (h a))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `h:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  ABBREV_TAC
   `Bc = {x | integral_element (subring_generated k v,l) (h:A->B) x}` THEN
  SUBGOAL_THEN
   `(e:B) IN Bc /\ (!a:A. a IN v ==> (h:A->B) a IN Bc) /\
    ring_carrier(subring_generated l Bc) = (Bc:B->bool) /\
    ring_carrier(subring_generated k v) = (v:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "Bc" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. basis_coordinates
         (subring_generated k v,subring_generated l Bc) (h:A->B) n g e i
        IN v`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `subring_generated k (v:A->bool)`;
                   `subring_generated l (Bc:B->bool)`; `n:num`; `g:num->B`;
                   `e:B`; `i:num`] BASIS_COORDINATES_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = basis_coordinates
         (subring_generated k v,subring_generated l Bc) (h:A->B) n g e` THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ (h:A->B) p IN ring_carrier l /\
    ~(h p = ring_0 l) /\ (ze:B) IN ring_carrier l /\
    (!x:A. x IN v ==> x IN ring_carrier k) /\
    (!x:B. x IN w1 ==> x IN ring_carrier l) /\
    (!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; RING_MONOMORPHISM_EQ_0;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (lam:num->A) i IN ring_carrier k /\
            (u:num->A) i IN ring_carrier k /\
            (h:A->B) (lam i) IN ring_carrier l /\
            h (u i) IN ring_carrier l /\ (zg:num->B) i IN ring_carrier l /\
            h (u i) IN w1 /\ h (u i) IN Bc /\ (g:num->B) i IN Bc`
  (LABEL_TAC "MB") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "G" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `i < (n:num)`))) THEN
    SUBGOAL_THEN `(u:num->A) i IN v /\ u i IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "O1" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(u:num->A) i IN ring_carrier k`)]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `subring_generated k (v:A->bool)`;
                   `subring_generated l (Bc:B->bool)`; `n:num`; `g:num->B`]
      FREE_BASIS_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l {i | i < n} (\i. ring_mul l ((h:A->B) (u i)) (g i)) = e`
  (LABEL_TAC "K1") THENL
   [MP_TAC(ISPECL [`h:A->B`; `subring_generated k (v:A->bool)`;
                   `subring_generated l (Bc:B->bool)`; `n:num`; `g:num->B`;
                   `e:B`] BASIS_COORDINATES_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN; CONJUNCT2 SUBRING_GENERATED]
    THEN ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i < (n:num)` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "MB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `i < (n:num)`))) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `sg = ring_sum k {i | i < n} (\i. ring_mul k ((lam:num->A) i) (u i))` THEN
  ABBREV_TAC
   `Z = ring_sum l {i | i < n} (\i. ring_mul l ((h:A->B) (u i)) (zg i))` THEN
  SUBGOAL_THEN `(sg:A) IN v /\ (Z:B) IN w1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sg"; "Z"] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "MB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `i < (n:num)`))) THEN
    USE_THEN "G" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `i < (n:num)`))) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e = ring_add l ((h:A->B) sg) (ring_mul l (h p) Z)`
  (LABEL_TAC "K2") THENL
   [REMOVE_THEN "K1" (SUBST1_TAC o SYM) THEN
    MAP_EVERY EXPAND_TAC ["sg"; "Z"] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `ring_sum l {i | i < n}
       (\i. ring_add l ((h:A->B) (ring_mul k (lam i) (u i)))
                       (ring_mul l (h p) (ring_mul l (h (u i)) (zg i))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "MB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `i < (n:num)`))) THEN
      USE_THEN "G" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [CONJUNCT2(CONJUNCT2(MATCH_MP th (ASSUME `i < (n:num)`)))]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL] THEN
      MATCH_MP_TAC lemmaT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "MB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `i < (n:num)`))) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`\i:num. ring_mul k ((lam:num->A) i) (u i)`; `{i:num | i < n}`]
       (MATCH_MP (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_SUM)
        (ASSUME `ring_homomorphism (k,l) (h:A->B)`))) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "MB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `i < (n:num)`))) THEN
      ASM_SIMP_TAC[RING_MUL];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "MB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `i < (n:num)`))) THEN
        ASM_SIMP_TAC[RING_MUL];
        DISCH_THEN SUBST1_TAC THEN REFL_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:A) IN ring_carrier k /\ (Z:B) IN ring_carrier l /\
    (h:A->B) sg IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_div k (ring_sub k sg (ring_1 k)) (p:A)` THEN
  ABBREV_TAC `c = ring_div k (ring_sub k sg (ring_1 k)) (p:A)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (h:A->B) c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_1];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A`; `sg:A`] lemmaK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let thA = CONJUNCT1 th and thB = CONJUNCT2 th in
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC thB] THEN
    SUBGOAL_THEN `(h:A->B) c = ring_sub l ze Z` ASSUME_TAC THENL
     [MATCH_MP_TAC lemmaF THEN
      MAP_EVERY EXISTS_TAC [`(h:A->B) p`; `(h:A->B) sg`] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC(AP_TERM `h:A->B` thA) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
                   RING_HOMOMORPHISM_1; RING_1];
      ALL_TAC] THEN
    USE_THEN "O1" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(c:A) IN ring_carrier k`))]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_REWRITE_TAC[]));;

(* THE NORM AT A SPLIT PLACE: if x = h(a) modulo h(p) at the split place w1  *)
(* and x = 1 modulo h(p) at every other valuation subring of l over v, then  *)
(* the norm of x is a modulo p.                                              *)
let VALUATION_SUBRING_NORM_SPLIT_PLACE = prove
 (`!(h:A->B) k l v p w1 a x.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h /\
        p IN v /\ ~(ring_inv k p IN v) /\
        (!c. c IN v /\ ~(ring_inv k c IN v)
             ==> ?d. d IN v /\ c = ring_mul k p d) /\
        valuation_subring l w1 /\
        (!c. c IN ring_carrier k ==> (h c IN w1 <=> c IN v)) /\
        (!z. z IN w1
             ==> ?z0 z1. z0 IN v /\ z1 IN w1 /\
                         z = ring_add l (h z0) (ring_mul l (h p) z1)) /\
        a IN v /\ x IN ring_carrier l /\
        (?z. z IN w1 /\ x = ring_add l (h a) (ring_mul l (h p) z)) /\
        (!w. valuation_subring l w /\
             (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v)) /\
             ~(w = w1)
             ==> ?z. z IN w /\ x = ring_add l (ring_1 l) (ring_mul l (h p) z))
        ==> ?b. b IN v /\
                algebra_norm (k,l) h x = ring_add k a (ring_mul k p b)`,
  let lemmaE1 = prove
   (`!l e gi hl hp zg:B.
        e IN ring_carrier l /\ gi IN ring_carrier l /\
        hl IN ring_carrier l /\
        hp IN ring_carrier l /\ zg IN ring_carrier l /\
        gi = ring_add l hl (ring_mul l hp zg)
        ==> ring_sub l (ring_mul l e gi) (ring_mul l hl e) =
            ring_mul l hp (ring_mul l e zg)`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemmaE2 = prove
   (`!l e gi hl hp z0:B.
        e IN ring_carrier l /\ gi IN ring_carrier l /\
        hl IN ring_carrier l /\
        hp IN ring_carrier l /\ z0 IN ring_carrier l /\
        e = ring_mul l hp z0
        ==> ring_sub l (ring_mul l e gi) (ring_mul l hl e) =
            ring_mul l hp (ring_mul l z0 (ring_sub l gi hl))`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemmaE3 = prove
   (`!l a b c:B.
        a IN ring_carrier l /\ b IN ring_carrier l /\ c IN ring_carrier l /\
        ring_sub l a b = c
        ==> a = ring_add l b c`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemmaX1 = prove
   (`!l x e ha ha1 hp zx ze:B.
        x IN ring_carrier l /\ e IN ring_carrier l /\
        ha IN ring_carrier l /\ ha1 IN ring_carrier l /\
        hp IN ring_carrier l /\ zx IN ring_carrier l /\
        ze IN ring_carrier l /\
        ha1 = ring_sub l ha (ring_1 l) /\
        x = ring_add l ha (ring_mul l hp zx) /\
        e = ring_add l (ring_1 l) (ring_mul l hp ze)
        ==> ring_sub l x (ring_add l (ring_1 l) (ring_mul l ha1 e)) =
            ring_mul l hp (ring_sub l zx (ring_mul l ha1 ze))`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemmaX2 = prove
   (`!l x e ha1 hp z z0:B.
        x IN ring_carrier l /\ e IN ring_carrier l /\
        ha1 IN ring_carrier l /\ hp IN ring_carrier l /\
        z IN ring_carrier l /\ z0 IN ring_carrier l /\
        x = ring_add l (ring_1 l) (ring_mul l hp z) /\
        e = ring_mul l hp z0
        ==> ring_sub l x (ring_add l (ring_1 l) (ring_mul l ha1 e)) =
            ring_mul l hp (ring_sub l z (ring_mul l ha1 z0))`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY(map2
   (fun n c -> if n = "" then ASSUME_TAC c else LABEL_TAC n c)
   [""; ""; ""; ""; ""; "PN"; "P"; ""; "O1"; "S"; ""; ""; "X1"; "XW"]
   (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w1:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:A. y IN v ==> y IN ring_carrier k) /\
    (!y:B. y IN w1 ==> y IN ring_carrier l) /\
    (!y:A. y IN ring_carrier k ==> (h:A->B) y IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ (a:A) IN ring_carrier k /\
    (h:A->B) p IN ring_carrier l /\ h a IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "PN" MP_TAC THEN
    ASM_REWRITE_TAC[RING_INV_0] THEN ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  USE_THEN "O1" (fun th -> ASSUME_TAC(EQ_MP
    (SYM(MATCH_MP th (ASSUME `(p:A) IN ring_carrier k`)))
    (ASSUME `(p:A) IN v`))) THEN
  USE_THEN "O1" (fun th -> ASSUME_TAC(EQ_MP
    (SYM(MATCH_MP th (ASSUME `(a:A) IN ring_carrier k`)))
    (ASSUME `(a:A) IN v`))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
                 `w1:B->bool`] VALUATION_SUBRING_SPLIT_PLACE_IDEMPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `ze:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "e1" o SYM)))
     (LABEL_TAC "EW")))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "NORM"))) THEN
  ABBREV_TAC `n = extension_degree (k,l) (h:A->B)` THEN
  SUBGOAL_THEN
   `!w:B->bool.
        valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> w subring_of l /\ (!y. y IN v ==> h y IN w) /\
            (!y. y IN w ==> y IN ring_carrier l)`
  (LABEL_TAC "OW") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`]
    VALUATION_SUBRING_INTEGRAL_EXTENSIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun ie ->
    SUBGOAL_THEN
     `!y:B. y IN w1 /\
            (!w. valuation_subring l w /\
                 (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v)) /\
                 ~(w = w1)
                 ==> y IN w)
            ==> integral_element (subring_generated k v,l) h y`
    (LABEL_TAC "INT") THENL
     [X_GEN_TAC `y:B` THEN STRIP_TAC THEN REWRITE_TAC[ie] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `w:B->bool = w1` THENL
       [ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y w. integral_element (subring_generated k v,l) (h:A->B) y /\
            valuation_subring l w /\
            (!c. c IN ring_carrier k ==> (h c IN w <=> c IN v))
            ==> y IN w`
    (LABEL_TAC "INW") THENL [REWRITE_TAC[ie] THEN MESON_TAC[]; ALL_TAC]) THEN
  SUBGOAL_THEN `integral_element (subring_generated k v,l) (h:A->B) e`
  ASSUME_TAC THENL
   [USE_THEN "INT" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "e1" (SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_1];
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      USE_THEN "EW" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      USE_THEN "OW" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_element (subring_generated k v,l) (h:A->B) x`
  ASSUME_TAC THENL
   [USE_THEN "INT" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "X1" (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL];
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      USE_THEN "XW" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      USE_THEN "OW" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated k v,l) (h:A->B) /\
    {x | integral_element (subring_generated k v,l) (h:A->B) x}
    subring_of l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[INTEGRAL_CLOSURE_SUBRING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> integral_element (subring_generated k v,l) (h:A->B) (g i) /\
            (g:num->B) i IN ring_carrier l`
  (LABEL_TAC "GI") THENL
   [MP_TAC(ISPECL
     [`h:A->B`; `subring_generated k (v:A->bool)`;
      `subring_generated l
        {x | integral_element (subring_generated k v,l) (h:A->B) x}`;
      `n:num`; `g:num->B`] FREE_BASIS_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM] THEN
    MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?la zz. la IN v /\ zz IN w1 /\
                    (g:num->B) i =
                    ring_add l ((h:A->B) la) (ring_mul l (h p) zz)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "S" MATCH_MP_TAC THEN
    USE_THEN "INW" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:num->A` (X_CHOOSE_THEN `zg:num->B`
    (LABEL_TAC "G"))) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`; `w1:B->bool`;
    `n:num`; `g:num->B`; `e:B`; `lam:num->A`; `zg:num->B`; `ze:B`]
   VALUATION_SUBRING_SPLIT_PLACE_COORDINATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "e1" (ACCEPT_TAC o SYM); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "T"))) THEN
  REMOVE_THEN "G" (fun th -> LABEL_TAC "G"
   (GEN `i:num` (DISCH `i < (n:num)`
     (let c = UNDISCH(SPEC `i:num` th) in
      CONJ (CONJUNCT1 c)
       (CONJ (CONJUNCT1(CONJUNCT2 c)) (SYM(CONJUNCT2(CONJUNCT2 c)))))))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?y. integral_element (subring_generated k v,l) (h:A->B) y /\
                ring_mul l e (g i) =
                ring_add l (ring_mul l (h (lam i)) e) (ring_mul l (h p) y)`
  (LABEL_TAC "E") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "G" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `i < (n:num)`))) THEN
    USE_THEN "GI" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `i < (n:num)`))) THEN
    SUBGOAL_THEN
     `(lam:num->A) i IN ring_carrier k /\ (h:A->B) (lam i) IN ring_carrier l /\
      (zg:num->B) i IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
      `ring_sub l (ring_mul l e ((g:num->B) i))
                  (ring_mul l ((h:A->B) (lam i)) e)`]
     VALUATION_SUBRING_OVER_DIVIDE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `w:B->bool = w1` THENL
       [EXISTS_TAC `ring_mul l e ((zg:num->B) i)` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
          ASM_REWRITE_TAC[] THEN USE_THEN "INW" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC lemmaE1 THEN ASM_REWRITE_TAC[]];
        USE_THEN "EW" (MP_TAC o SPEC `w:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `z0:B` (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "ez" o SYM))) THEN
        USE_THEN "OW" (MP_TAC o SPEC `w:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        EXISTS_TAC
         `ring_mul l z0 (ring_sub l ((g:num->B) i) ((h:A->B) (lam i)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[] THEN
          USE_THEN "INW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC lemmaE2 THEN ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    MATCH_MP_TAC lemmaE3 THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k a (ring_1 k) IN ring_carrier k /\
    ring_sub k a (ring_1 k) IN v /\
    (h:A->B) (ring_sub k a (ring_1 k)) IN ring_carrier l /\
    ring_sub l (h a) (ring_1 l) = h (ring_sub k a (ring_1 k)) /\
    ring_sub (subring_generated k v) a (ring_1 k) = ring_sub k a (ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_HOMOMORPHISM_SUB;
                 RING_HOMOMORPHISM_1; IN_SUBRING_SUB; IN_SUBRING_1] THEN
    REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `a1:A = ring_sub k a (ring_1 k)` THEN
  SUBGOAL_THEN `!w:B->bool.
        valuation_subring l w /\
        (!c. c IN ring_carrier k ==> ((h:A->B) c IN w <=> c IN v))
        ==> h a1 IN w`
  (LABEL_TAC "A1W") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(a1:A) IN ring_carrier k`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y. integral_element (subring_generated k v,l) (h:A->B) y /\
        ring_add l (ring_add l (ring_1 l) (ring_mul l (h a1) e))
                   (ring_mul l (h p) y) = x`
  (X_CHOOSE_THEN `y0:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Xeq")))
  THENL
   [MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `p:A`;
      `ring_sub l x (ring_add l (ring_1 l) (ring_mul l ((h:A->B) a1) e))`]
     VALUATION_SUBRING_OVER_DIVIDE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_1] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      USE_THEN "A1W" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_CASES_TAC `w:B->bool = w1` THENL
       [USE_THEN "X1" (X_CHOOSE_THEN `zx:B` (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "xz" o SYM))) THEN
        EXISTS_TAC `ring_sub l zx (ring_mul l ((h:A->B) a1) ze)` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
          MATCH_MP_TAC lemmaX1 THEN EXISTS_TAC `(h:A->B) a` THEN
          ASM_SIMP_TAC[]];
        USE_THEN "XW" (MP_TAC o SPEC `w:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "xw" o SYM))) THEN
        USE_THEN "EW" (MP_TAC o SPEC `w:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `z0:B` (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "ez" o SYM))) THEN
        USE_THEN "OW" (MP_TAC o SPEC `w:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        EXISTS_TAC `ring_sub l z (ring_mul l ((h:A->B) a1) z0)` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
          MATCH_MP_TAC lemmaX2 THEN ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    MATCH_MP_TAC lemmaE3 THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `Bc = {x | integral_element (subring_generated k v,l) (h:A->B) x}` THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated l Bc) = (Bc:B->bool) /\
    ring_carrier(subring_generated k v) = (v:A->bool) /\
    (!y:B. y IN Bc <=>
           integral_element (subring_generated k v,l) (h:A->B) y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "Bc" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "NORM" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `integral_element (subring_generated k v,l) (h:A->B) x`)]) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `subring_generated k (v:A->bool)`;
    `subring_generated l (Bc:B->bool)`; `n:num`; `g:num->B`; `p:A`; `e:B`;
    `lam:num->A`; `x:B`; `a:A`] ALGEBRA_NORM_RANK_ONE_CONGRUENCE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC(TAUT `p ==> (p ==> q) ==> q`) THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[finite_algebra];
    USE_THEN "G" (fun th -> MESON_TAC[th]);
    EXISTS_TAC `y0:B` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `c0:A` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN] THEN
    USE_THEN "T" (SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i < (n:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "G" (fun th -> MESON_TAC[th; ASSUME `i < (n:num)`]);
      MP_TAC(ISPECL [`h:A->B`; `subring_generated k (v:A->bool)`;
                     `subring_generated l (Bc:B->bool)`; `n:num`;
                     `g:num->B`; `e:B`; `i:num`]
        BASIS_COORDINATES_IN_CARRIER) THEN
      ASM_REWRITE_TAC[]]]);;

the_interface := mg_valnorm_split_saved_interface;;
type_invention_error := mg_valnorm_split_saved_tie;;
