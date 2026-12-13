(* ========================================================================= *)
(* The bound on the quotients of the rational classes of J_0(p): from the    *)
(* form by the Eisenstein part to the covering form.                         *)
(*                                                                           *)
(* A rational class x is in the Eisenstein part modulo q^m when, for some K, *)
(* every product of K operators N_s = T_s - eps(s) (s prime outside a set    *)
(* S0) carries x to a q^m-th multiple of a rational class. ST3_BQ_COVERING:  *)
(* at most B rational classes represent the Eisenstein part modulo the       *)
(* q^m-th multiples (MG_EISENSTEIN_BOUND_JOIN, FLT/                          *)
(* mg_eisenstein_bound_join.ml), so at most B rational classes represent ALL *)
(* rational classes up to an element t of hecke_alg outside the Eisenstein   *)
(* prime over q and q^m-th multiples.                                        *)
(*                                                                           *)
(* The proof is general algebra. On the finite group X of the q^m-torsion    *)
(* the N_s give finitely many maps, and each has a power N_s^d that is       *)
(* idempotent on X. The product t of the 1 - N_c^d over representatives c is *)
(* 1 modulo the Eisenstein ideal, and t times any product of sufficiently    *)
(* many N_s kills X (RING_IDEAL_PRODUCT_COVER, in a ring modulo the ideal of *)
(* the elements that kill X; MODULE_FINITE_STABLE_PRODUCT_KILLED). An        *)
(* element u that kills the q^m-torsion of a q^m-divisible module carries    *)
(* fixed elements to q^m-th multiples of fixed elements, when the group      *)
(* acts by module maps (GROUP_MODULE_KILL_TORSION_FIXED). So t x is in the   *)
(* Eisenstein part for every rational x (GROUP_MODULE_EISENSTEIN_PART), and  *)
(* representatives of the classes t x pull back to representatives of the x  *)
(* (COVER_REPRESENTATIVES_PULLBACK).                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)

let mg_step_three_bridge_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_step_three_steps.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_bound_join.ml";;

let mg_step_three_bridge_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rings: powers modulo an ideal. If u - v u lies in the ideal then so does  *)
(* u - v^c u; a nonzero power of an element of the ideal lies in it; and if  *)
(* a^i - a^n lies in the ideal for some i < n then some power a^d, d > 0,    *)
(* is idempotent modulo the ideal.                                           *)
(* ------------------------------------------------------------------------- *)

let RING_IDEAL_SUB_MUL_ITER = prove
 (`!(r:A ring) j u v.
        ring_ideal r j /\ u IN ring_carrier r /\ v IN ring_carrier r /\
        ring_sub r u (ring_mul r v u) IN j
        ==> !c. ring_sub r u (ring_mul r (ring_pow r v c) u) IN j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_MUL_LID; RING_SUB_REFL; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r u (ring_mul r (ring_pow r v (SUC c)) u):A =
    ring_add r (ring_sub r u (ring_mul r v u))
               (ring_mul r v (ring_sub r u (ring_mul r (ring_pow r v c) u)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r u (ring_mul r (ring_mul r v w) u):A =
      ring_add r (ring_sub r u (ring_mul r v u))
                 (ring_mul r v (ring_sub r u (ring_mul r w u)))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_SIMP_TAC[IN_RING_IDEAL_ADD; IN_RING_IDEAL_LMUL]]);;

let IN_RING_IDEAL_POW_NONZERO = prove
 (`!(r:A ring) j a d.
        ring_ideal r j /\ a IN j /\ ~(d = 0) ==> ring_pow r a d IN j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[NOT_SUC; ring_pow] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_POW]);;

let RING_IDEAL_IDEMPOTENT_POWER = prove
 (`!(r:A ring) j a i n.
        ring_ideal r j /\ a IN ring_carrier r /\ i < n /\
        ring_sub r (ring_pow r a i) (ring_pow r a n) IN j
        ==> ?d. ~(d = 0) /\
                ring_mul r (ring_pow r a d)
                           (ring_sub r (ring_1 r) (ring_pow r a d)) IN j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_EXISTS] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:num` THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_pow r (a:A) (i + SUC e) =
    ring_mul r (ring_pow r a (SUC e)) (ring_pow r a i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    DISCH_TAC] THEN
  EXISTS_TAC `i + (i * e + e + 1)` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `ring_pow r (a:A) i`;
                 `ring_pow r (a:A) (SUC e)`] RING_IDEAL_SUB_MUL_ITER) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(MP_TAC o SPEC `i + 1`) THEN
  SUBGOAL_THEN
   `ring_pow r (ring_pow r (a:A) (SUC e)) (i + 1) =
    ring_pow r a (i + (i * e + e + 1))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (a:A) (i + (i * e + e + 1)) =
    ring_mul r (ring_pow r a i) (ring_pow r a (i * e + e + 1))`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [th]) THENL
   [MATCH_MP_TAC RING_POW_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul r
     (ring_mul r (ring_pow r (a:A) i) (ring_pow r a (i * e + e + 1)))
     (ring_sub r (ring_1 r) (ring_pow r a (i + (i * e + e + 1)))) =
    ring_mul r (ring_pow r a (i * e + e + 1))
     (ring_sub r (ring_pow r a i)
       (ring_mul r (ring_pow r a (i + (i * e + e + 1))) (ring_pow r a i)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r u z) (ring_sub r (ring_1 r) b):A =
      ring_mul r z (ring_sub r u (ring_mul r b u))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Five memberships in an ideal, each by one identity of commutative rings:  *)
(* the cases of the induction in RING_IDEAL_PRODUCT_COVER_STEP below.        *)
(* ------------------------------------------------------------------------- *)

let RING_IDEAL_PRODUCT_COVER_LEMMA_1 = prove
 (`!(r:A ring) j b x y t w.
        ring_ideal r j /\ b IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ t IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r b w IN j
        ==> ring_mul r (ring_mul r (ring_mul r b x) y)
                       (ring_mul r (ring_1 r) (ring_mul r t w)) IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r (ring_mul r b x) y)
               (ring_mul r (ring_1 r) (ring_mul r t w)):A =
    ring_mul r (ring_mul r (ring_mul r x y) t) (ring_mul r b w)`
  SUBST1_TAC THENL
   [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_MUL]]);;

let RING_IDEAL_PRODUCT_COVER_LEMMA_2 = prove
 (`!(r:A ring) j x y t w.
        ring_ideal r j /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        t IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r y t IN j
        ==> ring_mul r (ring_mul r x y)
                       (ring_mul r (ring_1 r) (ring_mul r t w)) IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r x y)
               (ring_mul r (ring_1 r) (ring_mul r t w)):A =
    ring_mul r (ring_mul r x w) (ring_mul r y t)`
  SUBST1_TAC THENL
   [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_MUL]]);;

let RING_IDEAL_PRODUCT_COVER_LEMMA_3 = prove
 (`!(r:A ring) j a x y z p u.
        ring_ideal r j /\ a IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ z IN ring_carrier r /\ p IN ring_carrier r /\
        u IN ring_carrier r /\
        ring_sub r z a IN j /\
        ring_mul r (ring_mul r (ring_mul r a x) y) (ring_mul r p u) IN j
        ==> ring_mul r (ring_mul r x y) (ring_mul r (ring_mul r z p) u) IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r x y) (ring_mul r (ring_mul r z p) u):A =
    ring_add r
     (ring_mul r (ring_mul r (ring_mul r a x) y) (ring_mul r p u))
     (ring_mul r (ring_sub r z a)
                 (ring_mul r (ring_mul r x y) (ring_mul r p u)))`
  SUBST1_TAC THENL
   [RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_MUL]]);;

let RING_IDEAL_PRODUCT_COVER_LEMMA_4 = prove
 (`!(r:A ring) j x y z p u.
        ring_ideal r j /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        z IN ring_carrier r /\ p IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r (ring_mul r x (ring_mul r z y)) (ring_mul r p u) IN j
        ==> ring_mul r (ring_mul r x y) (ring_mul r (ring_mul r z p) u) IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r x y) (ring_mul r (ring_mul r z p) u):A =
    ring_mul r (ring_mul r x (ring_mul r z y)) (ring_mul r p u)`
  SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[]]);;

let RING_IDEAL_PRODUCT_COVER_LEMMA_5 = prove
 (`!(r:A ring) j t b.
        ring_ideal r j /\ t IN ring_carrier r /\ b IN j /\
        ring_sub r t (ring_1 r) IN j
        ==> ring_sub r (ring_mul r t (ring_sub r (ring_1 r) b)) (ring_1 r)
            IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r t (ring_sub r (ring_1 r) b)) (ring_1 r):A =
    ring_sub r (ring_sub r t (ring_1 r)) (ring_mul r t b)`
  SUBST1_TAC THENL
   [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_SUB; IN_RING_IDEAL_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Rings: products of a family f modulo an ideal j. Let prd l be the product *)
(* of the f s, s in the list l. Suppose that t0 times any product of n0      *)
(* factors congruent to members of cs lies in j, and that a^d (1 - a^d) lies *)
(* in j for a = f c0. Then t0 (1 - a^d) times any product of n0 + d factors  *)
(* congruent to members of c0 INSERT cs lies in j: among the factors either  *)
(* d are congruent to a, or n0 are congruent to members of cs. (Induction on *)
(* the list, with the factors met so far kept as a power a^e and a list l'.) *)
(* ------------------------------------------------------------------------- *)

let RING_IDEAL_PRODUCT_COVER_STEP = prove
 (`!(r:A ring) j (f:B->A) (prd:B list->A) P cs c0 d t0 n0.
        ring_ideal r j /\
        (!s. s IN P ==> f s IN ring_carrier r) /\
        prd [] = ring_1 r /\
        (!s l. prd (CONS s l) = ring_mul r (f s) (prd l)) /\
        c0 IN P /\ t0 IN ring_carrier r /\
        ring_mul r (ring_pow r (f c0) d)
                   (ring_sub r (ring_1 r) (ring_pow r (f c0) d)) IN j /\
        (!l. ALL (\s. s IN P /\ ?c. c IN cs /\ ring_sub r (f s) (f c) IN j)
                 l /\
             n0 <= LENGTH l
             ==> ring_mul r (prd l) t0 IN j)
        ==> !l e l'.
              ALL (\s. s IN P /\
                       ?c. c IN c0 INSERT cs /\
                           ring_sub r (f s) (f c) IN j) l /\
              ALL (\s. s IN P /\ ?c. c IN cs /\ ring_sub r (f s) (f c) IN j)
                  l' /\
              n0 + d <= LENGTH l + e + LENGTH l'
              ==> ring_mul r
                   (ring_mul r (ring_pow r (f c0) e) (prd l'))
                   (ring_mul r (prd l)
                      (ring_mul r t0
                         (ring_sub r (ring_1 r) (ring_pow r (f c0) d))))
                  IN j`,
  REPEAT GEN_TAC THEN INTRO_TAC "idl car p0 p1 c0 t0 idem ih" THEN
  SUBGOAL_THEN
   `!cc l. ALL (\s:B. s IN P /\
                      ?c. c IN cc /\ ring_sub r (f s) (f c) IN j) l
           ==> (prd l:A) IN ring_carrier r`
  (LABEL_TAC "pc") THENL
   [GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; RING_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->A) c0 IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a:A = (f:B->A) c0` THEN
  SUBGOAL_THEN
   `ring_pow r (a:A) d IN ring_carrier r /\
    ring_sub r (ring_1 r) (ring_pow r a d) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW]; ALL_TAC] THEN
  ABBREV_TAC `w:A = ring_sub r (ring_1 r) (ring_pow r a d)` THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `l':B list`] THEN
    ASM_REWRITE_TAC[ALL; LENGTH; ADD_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(prd (l':B list):A) IN ring_carrier r` ASSUME_TAC THENL
     [USE_THEN "pc" MATCH_MP_TAC THEN EXISTS_TAC `cs:B->bool` THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `d <= e \/ n0 <= LENGTH(l':B list)` MP_TAC THENL
     [UNDISCH_TAC `n0 + d <= e + LENGTH(l':B list)` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `e':num` SUBST1_TAC) THEN
      ASM_SIMP_TAC[RING_POW_ADD] THEN
      MATCH_MP_TAC RING_IDEAL_PRODUCT_COVER_LEMMA_1 THEN
      ASM_SIMP_TAC[RING_POW];
      DISCH_TAC THEN
      MATCH_MP_TAC RING_IDEAL_PRODUCT_COVER_LEMMA_2 THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a0:B`; `a1:B list`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `l':B list`] THEN
  ASM_REWRITE_TAC[ALL; LENGTH] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(prd (l':B list):A) IN ring_carrier r /\
    prd (a1:B list) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "pc" MATCH_MP_TAC THENL
     [EXISTS_TAC `cs:B->bool`; EXISTS_TAC `(c0:B) INSERT cs`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->A) a0 IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `c:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [SUBGOAL_THEN `ring_sub r ((f:B->A) a0) a IN j` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`SUC e`; `l':B list`]) THEN
    ASM_REWRITE_TAC[ring_pow] THEN ANTS_TAC THENL
     [UNDISCH_TAC
       `n0 + d <= SUC (LENGTH(a1:B list)) + e + LENGTH(l':B list)` THEN
      ARITH_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC RING_IDEAL_PRODUCT_COVER_LEMMA_3 THEN EXISTS_TAC `a:A` THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL];
    FIRST_X_ASSUM(MP_TAC o SPECL [`e:num`; `CONS (a0:B) l'`]) THEN
    ASM_REWRITE_TAC[ALL; LENGTH] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        UNDISCH_TAC
         `n0 + d <= SUC (LENGTH(a1:B list)) + e + LENGTH(l':B list)` THEN
        ARITH_TAC];
      DISCH_TAC] THEN
    MATCH_MP_TAC RING_IDEAL_PRODUCT_COVER_LEMMA_4 THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Rings: let j1, j2 be ideals and f a family of elements of j2, each with a *)
(* power f(s)^d, d > 0, that is idempotent modulo j1, and suppose that       *)
(* finitely many members represent the family modulo j1. Then there are t,   *)
(* congruent to 1 modulo j2, and n such that t times every product of n      *)
(* members of the family lies in j1. (Induction on the set of                *)
(* representatives; t is the product of the 1 - f(c)^d.)                     *)
(* ------------------------------------------------------------------------- *)

let RING_IDEAL_PRODUCT_COVER = prove
 (`!(r:A ring) j1 j2 (f:B->A) (prd:B list->A) P.
        ring_ideal r j1 /\ ring_ideal r j2 /\
        (!s. s IN P ==> f s IN j2) /\
        prd [] = ring_1 r /\
        (!s l. prd (CONS s l) = ring_mul r (f s) (prd l)) /\
        (!s. s IN P
             ==> ?d. ~(d = 0) /\
                     ring_mul r (ring_pow r (f s) d)
                       (ring_sub r (ring_1 r) (ring_pow r (f s) d)) IN j1) /\
        (?cs. FINITE cs /\ cs SUBSET P /\
              !s. s IN P ==> ?c. c IN cs /\ ring_sub r (f s) (f c) IN j1)
        ==> ?t n. t IN ring_carrier r /\
                  ring_sub r t (ring_1 r) IN j2 /\
                  !l. ALL (\s. s IN P) l /\ LENGTH l = n
                      ==> ring_mul r (prd l) t IN j1`,
  REPEAT GEN_TAC THEN INTRO_TAC "i1 i2 fj p0 p1 idem fin" THEN
  SUBGOAL_THEN `!s:B. s IN P ==> (f s:A) IN ring_carrier r`
  (LABEL_TAC "car") THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!cc l. ALL (\s:B. s IN P /\
                      ?c. c IN cc /\ ring_sub r (f s) (f c) IN j1) l
           ==> (prd l:A) IN ring_carrier r`
  (LABEL_TAC "pc") THENL
   [GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; RING_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cs. FINITE cs
         ==> cs SUBSET P
             ==> ?t n. (t:A) IN ring_carrier r /\
                       ring_sub r t (ring_1 r) IN j2 /\
                       !l. ALL (\s:B. s IN P /\
                                      ?c. c IN cs /\
                                          ring_sub r (f s) (f c) IN j1) l /\
                           n <= LENGTH l
                           ==> ring_mul r (prd l) t IN j1`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `1`] THEN
      ASM_SIMP_TAC[RING_1; RING_SUB_REFL; IN_RING_IDEAL_0] THEN
      LIST_INDUCT_TAC THEN
      REWRITE_TAC[ALL; LENGTH; ARITH; NOT_IN_EMPTY];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c0:B`; `cs:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") (K ALL_TAC)) THEN
    STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:A` (X_CHOOSE_THEN `n0:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ih"))))) THEN
    USE_THEN "idem" (MP_TAC o SPEC `c0:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(f:B->A) c0 IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r t0 (ring_sub r (ring_1 r) (ring_pow r ((f:B->A) c0) d)) IN
      ring_carrier r`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_POW]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul r t0 (ring_sub r (ring_1 r) (ring_pow r ((f:B->A) c0) d))`;
      `n0 + d`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_POW];
      MATCH_MP_TAC RING_IDEAL_PRODUCT_COVER_LEMMA_5 THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_POW_NONZERO THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `l:B list` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(prd (l:B list):A) IN ring_carrier r` ASSUME_TAC THENL
       [USE_THEN "pc" MATCH_MP_TAC THEN EXISTS_TAC `(c0:B) INSERT cs` THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `j1:A->bool`; `f:B->A`; `prd:B list->A`; `P:B->bool`;
        `cs:B->bool`; `c0:B`; `d:num`; `t0:A`; `n0:num`]
       RING_IDEAL_PRODUCT_COVER_STEP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`l:B list`; `0`; `[]:B list`]) THEN
      ASM_REWRITE_TAC[ALL; LENGTH; ADD_CLAUSES; ring_pow] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_MUL; RING_SUB; RING_POW]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REMOVE_THEN "fin" (X_CHOOSE_THEN `cs:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cs:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:B list` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC ALL_IMP THEN
  EXISTS_TAC `\s:B. s IN P` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A sequence in a finite set takes some value twice; the elements of the    *)
(* ring that kill a subset of a module form an ideal.                        *)
(* ------------------------------------------------------------------------- *)

let FINITE_IMAGE_NUM_COLLISION = prove
 (`!(f:num->A) s.
        FINITE s /\ (!n. f n IN s) ==> ?i n. i < n /\ f i = f n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[LT_CASES]
   `~(!m n:num. (f:num->A) m = f n ==> m = n)
    ==> ?i n. i < n /\ f i = f n`) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `(:num)` o MATCH_MP INFINITE_IMAGE_INJ) THEN
  REWRITE_TAC[num_INFINITE; INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]);;

let MODULE_ANNIHILATOR_IDEAL = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) X.
        module r (G,e) /\ X SUBSET group_carrier G
        ==> ring_ideal r
             {a | a IN ring_carrier r /\ !y. y IN X ==> e a y = group_id G}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [RING_0; RING_NEG; RING_ADD; RING_MUL; GROUP_ID; GROUP_INV_ID;
    GROUP_MUL_LID; MATCH_MP MODULE_0_SMUL th; MATCH_MP MODULE_NEG_SMUL th;
    MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
    MATCH_MP MODULE_SMUL_ID th]));;

(* ------------------------------------------------------------------------- *)
(* Modules: let X be a finite subset of a module, stable under the ring, and *)
(* ann the ideal of the elements that kill X. The elements of the ring act   *)
(* on X by finitely many maps: so every element has a power a^d, d > 0,      *)
(* idempotent modulo ann, and every family is represented modulo ann by      *)
(* finitely many of its members.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_FINITE_STABLE_COVER = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) X (f:C->A) P.
        module r (G,e) /\ FINITE X /\ X SUBSET group_carrier G /\
        (!a y. a IN ring_carrier r /\ y IN X ==> e a y IN X) /\
        (!s. s IN P ==> f s IN ring_carrier r)
        ==> (!a. a IN ring_carrier r
                 ==> ?d. ~(d = 0) /\
                         ring_mul r (ring_pow r a d)
                           (ring_sub r (ring_1 r) (ring_pow r a d)) IN
                         {a | a IN ring_carrier r /\
                              !y. y IN X ==> e a y = group_id G}) /\
            (?cs. FINITE cs /\ cs SUBSET P /\
                  !s. s IN P
                      ==> ?c. c IN cs /\
                              ring_sub r (f s) (f c) IN
                              {a | a IN ring_carrier r /\
                                   !y. y IN X ==> e a y = group_id G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ann = {a:A | a IN ring_carrier r /\
                 !y:B. y IN X ==> (e:A->B->B) a y = group_id G}` THEN
  SUBGOAL_THEN `ring_ideal r (ann:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ann" THEN MATCH_MP_TAC MODULE_ANNIHILATOR_IDEAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN X ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `res = \(a:A) (y:B). if y IN X then (e:A->B->B) a y else group_id G` THEN
  SUBGOAL_THEN
   `FINITE {g:B->B | (!y. y IN X ==> g y IN X) /\
                     (!y. ~(y IN X) ==> g y = group_id G)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> (res a:B->B) IN
              {g | (!y. y IN X ==> g y IN X) /\
                   (!y. ~(y IN X) ==> g y = group_id G)}`
  ASSUME_TAC THENL
   [EXPAND_TAC "res" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN ring_carrier r /\ b IN ring_carrier r /\
            (res a:B->B) = res b
            ==> ring_sub r a b IN ann`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["res"; "ann"] THEN
    REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_SMUL th;
      GROUP_DIV_EQ_ID]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_IDEAL_IDEMPOTENT_POWER THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\n:num. (res:A->B->B) (ring_pow r a n)`;
      `{g:B->B | (!y. y IN X ==> g y IN X) /\
                 (!y. ~(y IN X) ==> g y = group_id G)}`]
     FINITE_IMAGE_NUM_COLLISION) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s:C. (res:A->B->B) (f s)`; `P:C->bool`;
    `IMAGE (\s:C. (res:A->B->B) (f s)) P`] FINITE_SUBSET_IMAGE) THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  SUBGOAL_THEN `FINITE (IMAGE (\s:C. (res:A->B->B) (f s)) P)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{g:B->B | (!y. y IN X ==> g y IN X) /\
                (!y. ~(y IN X) ==> g y = group_id G)}` THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cs:C->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:C` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (SET_RULE
   `IMAGE (f:C->D) s = IMAGE f t
    ==> !x. x IN s ==> ?y. y IN t /\ f x = f y`)) THEN
  DISCH_THEN(MP_TAC o SPEC `s:C`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Modules: a list of scalars acting one after the other is the action of    *)
(* their product; and, for a finite stable subset X and an ideal j: for a    *)
(* family f of elements of j there are t, congruent to 1 modulo j, and n     *)
(* such that every product of n members of the family kills t X.             *)
(* ------------------------------------------------------------------------- *)

let MODULE_ITLIST_SMUL_FACTOR = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (f:C->A) P t y l.
        module r (G,e) /\ (!s. s IN P ==> f s IN ring_carrier r) /\
        t IN ring_carrier r /\ y IN group_carrier G /\
        ALL (\s. s IN P) l
        ==> ITLIST (\s x. ring_mul r (f s) x) l (ring_1 r) IN
            ring_carrier r /\
            ITLIST (\s z. e (f s) z) l (e t y) =
            e (ring_mul r (ITLIST (\s x. ring_mul r (f s) x) l (ring_1 r)) t)
              y`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPLICATE_TAC 4 DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; ITLIST] THENL
   [ASM_SIMP_TAC[RING_1; RING_MUL_LID];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [RING_MUL; GSYM RING_MUL_ASSOC; MATCH_MP MODULE_MUL_SMUL th;
      MATCH_MP MODULE_SMUL th])]);;

let MODULE_FINITE_STABLE_PRODUCT_KILLED = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) X j (f:C->A) P.
        module r (G,e) /\ FINITE X /\ X SUBSET group_carrier G /\
        (!a y. a IN ring_carrier r /\ y IN X ==> e a y IN X) /\
        ring_ideal r j /\ (!s. s IN P ==> f s IN j)
        ==> ?t n. t IN ring_carrier r /\
                  ring_sub r t (ring_1 r) IN j /\
                  !l y. ALL (\s. s IN P) l /\ LENGTH l = n /\ y IN X
                        ==> ITLIST (\s z. e (f s) z) l (e t y) = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s:C. s IN P ==> (f s:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN X ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `X:B->bool`; `f:C->A`;
    `P:C->bool`] MODULE_FINITE_STABLE_COVER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `X:B->bool`]
    MODULE_ANNIHILATOR_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ann = {a:A | a IN ring_carrier r /\
                 !y:B. y IN X ==> (e:A->B->B) a y = group_id G}` THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ann:A->bool`; `j:A->bool`; `f:C->A`;
    `\l:C list. ITLIST (\s x. ring_mul r ((f:C->A) s) x) l (ring_1 r)`;
    `P:C->bool`] RING_IDEAL_PRODUCT_COVER) THEN
  REWRITE_TAC[ITLIST] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:C list`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:C->A`; `P:C->bool`; `t:A`;
    `y:B`; `l:C list`] MODULE_ITLIST_SMUL_FACTOR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:C list`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "ann" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Modules with a group acting by module maps: if the module is              *)
(* n-divisible and u kills its n-torsion, then u carries every fixed         *)
(* element x to the n-th multiple of a fixed element (u y for any y with     *)
(* n y = x: the classes g y - y are n-torsion).                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_KILL_TORSION_FIXED = prove
 (`!(r:A ring) (gg:C group) (G:B group) (e:A->B->B) (act:C->B->B) u n x.
        group_module r gg (G,e) act /\ u IN ring_carrier r /\
        (!z. z IN group_carrier G
             ==> ?y. y IN group_carrier G /\ group_pow G y n = z) /\
        (!y. y IN group_carrier G /\ group_pow G y n = group_id G
             ==> e u y = group_id G) /\
        x IN group_carrier G /\
        (!g. g IN group_carrier gg ==> act g x = x)
        ==> ?w. w IN group_carrier G /\
                (!g. g IN group_carrier gg ==> act g w = w) /\
                e u x = group_pow G w n`,
  REPEAT GEN_TAC THEN INTRO_TAC "gm u dv kill x fx" THEN
  USE_THEN "gm" (STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REMOVE_THEN "dv" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(e:A->B->B) u y` THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_POW th)]) THEN
  X_GEN_TAC `g:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_homomorphism (G,G) ((act:C->B->B) g)` ASSUME_TAC THENL
   [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(act:C->B->B) g y IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G ((act:C->B->B) g y) n = x` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  REMOVE_THEN "kill" (MP_TAC o SPEC
   `group_div G ((act:C->B->B) g y) y`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [GROUP_DIV; ABELIAN_GROUP_POW_OF_DIV; GROUP_DIV_REFL;
    MATCH_MP MODULE_SMUL_DIV th; MATCH_MP MODULE_SMUL th;
    GROUP_DIV_EQ_ID]));;

(* ------------------------------------------------------------------------- *)
(* A module with a group acting by module maps, n-divisible with finite      *)
(* n-torsion; j an ideal and f a family of elements of j. Then there are t,  *)
(* congruent to 1 modulo j, and m such that every product of m members of    *)
(* the family carries t x, for every fixed x, to the n-th multiple of a      *)
(* fixed element.                                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_EISENSTEIN_PART = prove
 (`!(r:A ring) (gg:D group) (G:B group) (e:A->B->B) (act:D->B->B) n j
    (f:C->A) P.
        group_module r gg (G,e) act /\
        FINITE {y | y IN group_carrier G /\ group_pow G y n = group_id G} /\
        (!z. z IN group_carrier G
             ==> ?y. y IN group_carrier G /\ group_pow G y n = z) /\
        ring_ideal r j /\ (!s. s IN P ==> f s IN j)
        ==> ?t m. t IN ring_carrier r /\
                  ring_sub r t (ring_1 r) IN j /\
                  !l x. ALL (\s. s IN P) l /\ LENGTH l = m /\
                        x IN group_carrier G /\
                        (!g. g IN group_carrier gg ==> act g x = x)
                        ==> ?w. w IN group_carrier G /\
                                (!g. g IN group_carrier gg
                                     ==> act g w = w) /\
                                ITLIST (\s z. e (f s) z) l (e t x) =
                                group_pow G w n`,
  REPEAT GEN_TAC THEN INTRO_TAC "gm fin dv idl fj" THEN
  USE_THEN "gm" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `!s:C. s IN P ==> (f s:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`;
    `{y:B | y IN group_carrier G /\ group_pow G y n = group_id G}`;
    `j:A->bool`; `f:C->A`; `P:C->bool`]
   MODULE_FINITE_STABLE_PRODUCT_KILLED) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_POW th);
      MATCH_MP MODULE_SMUL_ID th]);
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kl"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:C list`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(GEN `y:B` (ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:C->A`; `P:C->bool`; `t:A`;
    `y:B`; `l:C list`] MODULE_ITLIST_SMUL_FACTOR)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u:A = ring_mul r
           (ITLIST (\s x. ring_mul r ((f:C->A) s) x) l (ring_1 r)) t` THEN
  DISCH_THEN(LABEL_TAC "it") THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `gg:D group`; `G:B group`; `e:A->B->B`; `act:D->B->B`;
    `u:A`; `n:num`; `x:B`] GROUP_MODULE_KILL_TORSION_FIXED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    USE_THEN "it" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "kl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "it" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Groups: if at most B elements r represent the images                      *)
(* tt x, x in a subgroup H, modulo n-th powers, then at most B elements of H *)
(* represent H itself modulo the elements that tt carries to n-th powers:    *)
(* for every r that is met choose one x with tt x / r an n-th power.         *)
(* ------------------------------------------------------------------------- *)

let GROUP_DIV_DIV_CANCEL = prove
 (`!G (a:A) b c.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
        ==> group_div G (group_div G a c) (group_div G b c) =
            group_div G a b`,
  GROUP_TAC);;

let COVER_REPRESENTATIVES_PULLBACK = prove
 (`!(G:A group) H (tt:A->A) n B R.
        abelian_group G /\ H subgroup_of G /\
        group_homomorphism (G,G) tt /\ (!x. x IN H ==> tt x IN H) /\
        FINITE R /\ CARD R <= B /\ R SUBSET H /\
        (!x. x IN H
             ==> ?r w. r IN R /\ w IN H /\
                       group_div G (tt x) r = group_pow G w n)
        ==> ?R'. FINITE R' /\ CARD R' <= B /\ R' SUBSET H /\
                 !x. x IN H
                     ==> ?r w. r IN R' /\ w IN H /\
                               tt (group_div G x r) = group_pow G w n`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab sub hom stab fin card rh cov" THEN
  SUBGOAL_THEN `!x:A. x IN H ==> x IN group_carrier G`
  (LABEL_TAC "hg") THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:A. ?y. (?x. x IN H /\
                   ?w. w IN H /\
                       group_div G ((tt:A->A) x) r = group_pow G w n)
              ==> y IN H /\
                  ?w. w IN H /\ group_div G (tt y) r = group_pow G w n`
  MP_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:A->A` (LABEL_TAC "rho")) THEN
  ABBREV_TAC
   `R0 = {r:A | r IN R /\
                ?x. x IN H /\
                    ?w. w IN H /\
                        group_div G ((tt:A->A) x) r = group_pow G w n}` THEN
  SUBGOAL_THEN `FINITE (R0:A->bool) /\ CARD R0 <= B` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(R0:A->bool) SUBSET R` ASSUME_TAC THENL
     [EXPAND_TAC "R0" THEN SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    TRANS_TAC LE_TRANS `CARD(R:A->bool)` THEN ASM_SIMP_TAC[CARD_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (rho:A->A) R0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `CARD(R0:A->bool)` THEN ASM_SIMP_TAC[CARD_IMAGE_LE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "R0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REMOVE_THEN "cov" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  USE_THEN "rho" (MP_TAC o SPEC `r:A`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`(rho:A->A) r`; `group_div G w (v:A)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN EXPAND_TAC "R0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[IN_SUBGROUP_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN group_carrier G /\ rho (r:A) IN group_carrier G /\
    r IN group_carrier G /\ w IN group_carrier G /\ v IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(tt:A->A) x IN group_carrier G /\ tt (rho (r:A)) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_SELF_IN]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_POW_OF_DIV] THEN
  MP_TAC(ISPECL [`G:A group`; `(tt:A->A) x`; `(tt:A->A) (rho (r:A))`; `r:A`]
    GROUP_DIV_DIV_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The rational classes of J_0(p) once more, and the element t for J_0(p):   *)
(* hecke_alg acts on J_0(p), the automorphisms of k act by module maps, the  *)
(* q^m-torsion is finite and J_0(p) is divisible; the operators              *)
(* T_s - eps(s) lie in the Eisenstein ideal, and an element congruent to 1   *)
(* modulo that ideal has Eisenstein value 1, so lies outside the Eisenstein  *)
(* prime over q.                                                             *)
(* ------------------------------------------------------------------------- *)

let IN_JZERO_RATIONAL = prove
 (`!(k:A ring) (h:real->A) p x.
        x IN jzero_rational k h p <=>
        x IN group_carrier (jzero k h p) /\
        !g. g IN group_carrier (galois_group(subfield_generated k {},k) I)
            ==> mg_jzero_act k g x = x`,
  REWRITE_TAC[jzero_rational; IN_ELIM_THM]);;

let ST3_EISENSTEIN_PART_ELEMENT = prove
 (`!(k:A ring) (h:real->A) p q m S0.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\ prime q
    ==> ?t K.
          t IN ring_carrier hecke_alg /\
          ~(t IN eisenstein_maximal_ideal p q) /\
          !l x. ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = K /\
                x IN group_carrier (jzero k h p) /\
                (!g. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I)
                     ==> mg_jzero_act k g x = x)
                ==> ?w. w IN group_carrier (jzero k h p) /\
                        (!g. g IN group_carrier
                               (galois_group(subfield_generated k {},k) I)
                             ==> mg_jzero_act k g w = w) /\
                        ITLIST
                         (\s y. hecke_module_bar k h p
                                 (ring_sub hecke_alg (hecke_gen s)
                                   (ring_of_int hecke_alg
                                     (eisenstein_system p s)))
                                 y) l (hecke_module_bar k h p t x) =
                        group_pow (jzero k h p) w (q EXP m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q EXP m = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `galois_group (subfield_generated (k:A ring) {},k) I`;
    `jzero (k:A ring) h p`; `hecke_module_bar (k:A ring) h p`;
    `mg_jzero_act (k:A ring)`; `q EXP m`; `eisenstein_ideal p`;
    `\s. ring_sub hecke_alg (hecke_gen s)
           (ring_of_int hecke_alg (eisenstein_system p s))`;
    `{s | prime s /\ ~(s IN S0)}`] GROUP_MODULE_EISENSTEIN_PART) THEN
  REWRITE_TAC[RING_IDEAL_EISENSTEIN_IDEAL; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC JZERO_GALOIS_GROUP_MODULE_GEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:mg_jzero_class` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `&(q EXP m):int`]
        JZERO_ZPOW_SURJECTIVE) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; GROUP_NPOW] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_EISENSTEIN_IDEAL; RING_SUB; RING_OF_INT;
                   HECKE_GEN_IN_CARRIER] THEN
      MP_TAC(SPEC `p:num` EISENSTEIN_CHARACTER) THEN STRIP_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC
       [MATCH_MP RING_HOMOMORPHISM_SUB th; RING_OF_INT;
        HECKE_GEN_IN_CARRIER]) THEN
      REWRITE_TAC[ring_sub; INTEGER_RING] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(num->num)->int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `K:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IN_EISENSTEIN_IDEAL; IN_EISENSTEIN_MAXIMAL_IDEAL; RING_SUB;
               RING_1] THEN
  MP_TAC(SPEC `p:num` EISENSTEIN_CHARACTER) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_1 th;
    RING_1]) THEN
  REWRITE_TAC[ring_sub; INTEGER_RING] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (INT_ARITH
   `x + -- &1 = &0 ==> x = (&1:int)`)) THEN
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* The bridge: the bound by the Eisenstein part gives the covering bound,    *)
(* with the same prime q and the same B. For m take the element t above:     *)
(* t x lies in the Eisenstein part modulo q^m for every rational x, and one  *)
(* x is chosen for each representative of the classes t x.                   *)
(* ------------------------------------------------------------------------- *)

let ST3_BQ_COVERING = prove
 (`(!(k:A ring) (h:real->A) p.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\
    ~(p = 2) /\ ~(p = 3) /\ ~(p = 5) /\ ~(p = 7) /\ ~(p = 13)
    ==> ?q B.
          prime q /\
          q divides
          group_element_order (jzero k h p) (cuspidal_class k h p) /\
          !m. ?R. FINITE R /\ CARD R <= B /\
                  (!r. r IN R
                       ==> r IN group_carrier (jzero k h p) /\
                           !g. g IN group_carrier
                                 (galois_group(subfield_generated k {},k) I)
                               ==> mg_jzero_act k g r = r) /\
                  !x. x IN group_carrier (jzero k h p) /\
                      (!g. g IN group_carrier
                             (galois_group(subfield_generated k {},k) I)
                           ==> mg_jzero_act k g x = x)
                      ==> ?r t w.
                            r IN R /\
                            t IN ring_carrier hecke_alg /\
                            ~(t IN eisenstein_maximal_ideal p q) /\
                            w IN group_carrier (jzero k h p) /\
                            (!g. g IN group_carrier
                                  (galois_group
                                    (subfield_generated k {},k) I)
                                 ==> mg_jzero_act k g w = w) /\
                            hecke_module_bar k h p t
                              (group_div (jzero k h p) x r) =
                            group_pow (jzero k h p) w (q EXP m))`,
  MP_TAC MG_EISENSTEIN_BOUND_JOIN THEN
  DISCH_THEN(LABEL_TAC "eis") THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `h:real->A`; `p:num`] THEN STRIP_TAC THEN
  REMOVE_THEN "eis" (MP_TAC o SPECL [`k:A ring`; `h:real->A`; `p:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `S0:num->bool`
   (X_CHOOSE_THEN `B:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eis"))))))) THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `B:num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:num` THEN
  REMOVE_THEN "eis" (MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rat") (LABEL_TAC "cov"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`; `S0:num->bool`]
   ST3_EISENSTEIN_PART_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->num)->int` (X_CHOOSE_THEN `K:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "part"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q:num`;
    `hecke_module_bar (k:A ring) h p t`] ST3_MULTIPLIER_FACTS) THEN
  ASM_REWRITE_TAC[eisenstein_multipliers; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `t:(num->num)->int` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "stab" o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) h p`; `jzero_rational (k:A ring) h p`;
    `hecke_module_bar (k:A ring) h p t`; `q EXP m`; `B:num`;
    `R:mg_jzero_class->bool`] COVER_REPRESENTATIVES_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_JZERO_RATIONAL] THEN
      USE_THEN "rat" ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC
     `hecke_module_bar (k:A ring) h p t x`) THEN
    REWRITE_TAC[IN_JZERO_RATIONAL; GSYM CONJ_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "stab" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_JZERO_RATIONAL]) THEN
    ASM_REWRITE_TAC[IN_JZERO_RATIONAL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `K:num` THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
    USE_THEN "part" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_JZERO_RATIONAL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R':mg_jzero_class->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov'")))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN
  REMOVE_THEN "cov'" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:mg_jzero_class`
   (X_CHOOSE_THEN `w:mg_jzero_class` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`r:mg_jzero_class`; `t:(num->num)->int`; `w:mg_jzero_class`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_step_three_bridge_saved_interface;;
type_invention_error := mg_step_three_bridge_saved_tie;;
