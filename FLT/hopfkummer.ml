(* ========================================================================= *)
(* For the flat tangent bound. The target, in the setting of flatcases.ml    *)
(* and flatordinary.ml: for a finite free cocommutative Hopf algebra s over  *)
(* Z_p whose points are killed by p, with a Galois-stable subgroup n of the  *)
(* points on which the inertia acts by the cyclotomic character and the      *)
(* inertia acting trivially on the points modulo n, there is a finite set U  *)
(* of units of c whose p-th powers are inertia-fixed such that every inertia *)
(* element fixing U fixes every point.                                       *)
(*                                                                           *)
(* The route has four bricks. (R1) The inertia-fixed integral elements O of  *)
(* c form a DVR with uniformizer p, its units are the elements with g = 1,   *)
(* and an automorphism of c is in the inertia exactly when it fixes O        *)
(* pointwise (PADIC_INERTIA_FIXED_INTEGERS and                               *)
(* PADIC_INERTIA_FIXED_INTEGERS_GALOIS).                                     *)
(* (F) A functional calculus for c-valued functionals on s, written as their *)
(* vectors of values on a basis b with dual basis l: the Cartier points of s *)
(* are multiplicative on convolutions of such vectors and separate them, so  *)
(* the convolution of points with vectors is associative and unital. (E)     *)
(* Integral idempotents for the classes of Cartier points modulo the         *)
(* annihilator of n (PADIC_CARTIER_CLASS_IDEMPOTENT). (K) The Kummer units:  *)
(* for each point q, each class and a suitable basis element y, the value    *)
(* (q*E)(y) is a unit, the inertia multiplies it by a p-th root of unity,    *)
(* and these units determine the inertia action on the points                *)
(* (HOPF_POINTS_PADIC_INERTIA_KUMMER_UNITS, the target). The last section    *)
(* applies it to the lifts E_z of flatordinary.ml, which gives               *)
(* FLAT_EXTENSION_PADIC_ORDINARY_UNIT.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

needs "FLT/ordinaryunit.ml";;

(* ------------------------------------------------------------------------- *)
(* The inertia-fixed integers (R1), general part. For a set G of ring        *)
(* endomorphisms of a field c with a nonarchimedean absolute value g, the    *)
(* fixed elements of the unit ball form a subring whose units are the        *)
(* elements with g = 1 (FIXED_UNIT_BALL_SUBRING, FIXED_UNIT_BALL_UNIT). A    *)
(* subring O of a field with a nonunit q such that every nonzero element of  *)
(* O is a power of q times a unit is a DVR in which q is irreducible         *)
(* (DVR_SUBRING_UNIFORMIZER_DECOMPOSITION), and FIXED_UNIT_BALL_DVR applies  *)
(* this to the fixed unit ball. GALOIS_GROUP_FIELD_OF_FRACTIONS identifies   *)
(* the Galois group over a domain with the one over its field of fractions,  *)
(* roots of unity have absolute value 1 (ABSOLUTE_VALUE_ROOT_OF_UNITY), and  *)
(* a finite sum of terms with g < b has g < b                                *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT, the strict form of            *)
(* localfield_l2g.ml's NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE).           *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_FIELD_OF_FRACTIONS = prove
 (`!(r:A ring) (k:B ring) (l:C ring) i h.
        field_of_fractions(r,k) i /\ field_extension(k,l) h
        ==> galois_group(r,l) (h o i) = galois_group(k,l) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_of_fractions; field_extension] THEN
  STRIP_TAC THEN REWRITE_TAC[galois_group] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `f:C->C` THEN
  ASM_CASES_TAC `ring_automorphism l (f:C->C)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    GEN_REWRITE_RULE I [ring_automorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(r:A ring,k:B ring) i`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k:B ring,l:C ring) h`)) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
    is_forall(concl th) && is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(i:A->B) a IN ring_carrier k /\ i b IN ring_carrier k /\
    ~(i b = ring_0 k) /\ ~((h:B->C)(i b) = ring_0 l) /\
    h(i b) IN ring_carrier l /\ h y IN ring_carrier l /\
    (f:C->C)(h y) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:B->C)(i(b:A))) (h y) = h(i a)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(i:A->B) a`)) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(k:B ring,l:C ring) h`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  EXISTS_TAC `l:C ring` THEN EXISTS_TAC `(h:B->C)(i(b:A))` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul l ((f:C->C)((h:B->C)(i(b:A)))) (f(h(y:B)))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(f:C->C)(ring_mul l ((h:B->C)(i(b:A))) (h(y:B)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(l:C ring,l) f`)) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let FIXED_UNIT_BALL_SUBRING = prove
 (`!(c:C ring) g G.
        field c /\ nonarchimedean_absolute_value c g /\
        (!t. t IN G ==> ring_homomorphism(c,c) t)
        ==> {x | x IN ring_carrier c /\ g x <= &1 /\ !t. t IN G ==> t x = x}
            subring_of c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonarchimedean_absolute_value] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_0];
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_0]; REAL_ARITH_TAC];
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    REWRITE_TAC[RING_1];
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`] ABSOLUTE_VALUE_1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_MESON_TAC[RING_HOMOMORPHISM_1];
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `x:C`] ABSOLUTE_VALUE_NEG) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[RING_HOMOMORPHISM_NEG]];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `max ((g:C->real) x) (g y)` THEN
      ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1:real` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]]]);;

let FIXED_UNIT_BALL_UNIT = prove
 (`!(c:C ring) g G x.
        field c /\ nonarchimedean_absolute_value c g /\
        (!t. t IN G ==> ring_homomorphism(c,c) t) /\
        x IN {x | x IN ring_carrier c /\ g x <= &1 /\ !t. t IN G ==> t x = x}
        ==> (ring_unit (subring_generated c
               {x | x IN ring_carrier c /\ g x <= &1 /\
                    !t. t IN G ==> t x = x}) x <=>
             g x = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `G:(C->C)->bool`]
    FIXED_UNIT_BALL_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
  UNDISCH_TAC `(x:C) IN {x | x IN ring_carrier c /\ (g:C->real) x <= &1 /\
                            !t. t IN G ==> t x = x}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value] o
    check (fun th -> concl th = `absolute_value c (g:C->real)`)) THEN
  ASM_CASES_TAC `x = ring_0(c:C ring)` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_0]; REAL_ARITH_TAC];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_inv c x IN ring_carrier c /\
                (g:C->real) x * g(ring_inv c x) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:C`; `ring_inv c x:C`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_mul"))
        (concl th))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (g:C->real)(ring_inv c x) /\ &0 <= g x`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`(g:C->real) x`; `(g:C->real)(ring_inv c x)`; `&1:real`]
      REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `(g:C->real)(ring_inv c x) = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:C->real) x * g(ring_inv c x) = &1` THEN
      ASM_REWRITE_TAC[REAL_MUL_LID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[]]);;

let DVR_SUBRING_UNIFORMIZER_DECOMPOSITION = prove
 (`!(c:A ring) O q.
     field c /\ O subring_of c /\ q IN O /\ ~(q = ring_0 c) /\
     ~(ring_unit (subring_generated c O) q) /\
     (!z. z IN O /\ ~(z = ring_0 c)
          ==> ?n u. ring_unit (subring_generated c O) u /\
                    ring_mul c (ring_pow c q n) u = z)
     ==> DVR(subring_generated c O) /\
         ring_irreducible (subring_generated c O) q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `!x:A. x IN O ==> x IN ring_carrier c` (LABEL_TAC "inc") THENL
   [UNDISCH_TAC `(O:A->bool) SUBSET ring_carrier c` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier c` ASSUME_TAC THENL
   [USE_THEN "inc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_unit (subring_generated c O) x <=>
        x IN O /\ ~(x = ring_0 c) /\ ring_inv c x IN (O:A->bool)`
  (LABEL_TAC "unit") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "inc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow c q n IN (O:A->bool)` (LABEL_TAC "powO") THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN O
        ==> (~ring_unit (subring_generated c O) z <=>
             ?w. w IN O /\ z = ring_mul c q w:A)`
  (LABEL_TAC "nu") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `z = ring_0(c:A ring)` THENL
       [EXISTS_TAC `ring_0(c:A ring)` THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ALL_TAC] THEN
      USE_THEN "dec" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(u:A) IN O /\ ~(u = ring_0 c) /\ ring_inv c u IN O`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_unit (subring_generated c O) (u:A)` THEN
        USE_THEN "unit" (fun th -> REWRITE_TAC[th]);
        ALL_TAC] THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier c` ASSUME_TAC THENL
       [USE_THEN "inc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
        (SPEC `n:num` num_CASES) THENL
       [UNDISCH_TAC `~ring_unit (subring_generated c O) (z:A)` THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `z:A`)) THEN
        ASM_SIMP_TAC[ring_pow; RING_MUL_LID] THEN
        USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `ring_mul c (ring_pow c q m) u:A` THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
            rand(concl th) = `z:A`)) THEN
          ASM_SIMP_TAC[ring_pow; RING_MUL_ASSOC; RING_POW]]];
      DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (ASSUME_TAC o SYM))) THEN
      USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      UNDISCH_TAC `~ring_unit (subring_generated c O) (q:A)` THEN
      USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(w:A) IN ring_carrier c /\ z IN ring_carrier c /\
                    ring_inv c z IN ring_carrier c`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN USE_THEN "inc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv c q = ring_mul c w (ring_inv c z):A`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_MUL] THEN
        MP_TAC(ISPECL [`c:A ring`; `q:A`; `w:A`; `ring_inv c z:A`]
          RING_MUL_ASSOC) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[FIELD_MUL_RINV];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN O /\ y IN O ==> ring_mul c x y IN O`
  (LABEL_TAC "mulO") THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (subring_generated c (O:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_irreducible (subring_generated c O) (q:A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_irreducible; SUBRING_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p \/ q <=> ~(~p /\ ~q)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    USE_THEN "nu" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC) THEN
    USE_THEN "nu" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `b':A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~ring_unit (subring_generated c O) (q:A)` THEN
    USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a':A) IN ring_carrier c /\ b' IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "inc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul c q (ring_mul c a' b') = ring_1 c:A`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`c:A ring`; `q:A`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_1] THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
        (fun th -> concl th = `ring_mul c a b = q:A`)) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check
        (fun th -> concl th = `a = ring_mul c q a':A`)) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check
        (fun th -> concl th = `b = ring_mul c q b':A`)) THEN
      ASM_SIMP_TAC[RING_MUL_AC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv c q = ring_mul c a' b':A` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_MUL];
      USE_THEN "mulO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DVR] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EUCLIDEAN_DOMAIN_IMP_PID THEN
    ASM_REWRITE_TAC[euclidean_ring] THEN
    EXISTS_TAC
     `\z:A. @n. ?u. (u IN O /\ ~(u = ring_0 c) /\ ring_inv c u IN O) /\
                   ring_mul c (ring_pow c q n) u = z` THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier c /\ b IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "inc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `a = ring_0(c:A ring)` THENL
     [MAP_EVERY EXISTS_TAC [`ring_0(c:A ring)`; `ring_0(c:A ring)`] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0];
      ALL_TAC] THEN
    USE_THEN "dec" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC
     `i = @n. ?u. (u IN O /\ ~(u = ring_0 c) /\ ring_inv c u IN O) /\
                  ring_mul c (ring_pow c q n) u = a:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "dec" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC
     `j = @n. ?u. (u IN O /\ ~(u = ring_0 c) /\ ring_inv c u IN O) /\
                  ring_mul c (ring_pow c q n) u = b:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    (SUBGOAL_THEN `(u:A) IN ring_carrier c /\ v IN ring_carrier c /\
                ring_inv c v IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "inc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `(j:num) <= i \/ i < j`) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_mul c (ring_pow c q (i - j)) (ring_mul c u (ring_inv c v)):A`;
      `ring_0(c:A ring)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "mulO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "mulO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `a:A`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `b:A`)) THEN
    SUBGOAL_THEN `i = j + (i - j):num` (fun th -> GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_ADD_RZERO; RING_MUL; RING_POW;
                 RING_INV] THEN
    SUBGOAL_THEN `ring_mul c v (ring_inv c v) = ring_1 c:A` MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow c q j IN ring_carrier c /\
                  ring_pow c q (i - j) IN ring_carrier (c:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (v:A) iv = ring_1 r
      ==> ring_add r (ring_mul r (ring_mul r x v)
                       (ring_mul r y (ring_mul r u iv))) (ring_0 r) =
          ring_mul r (ring_mul r x y) u`) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`ring_0(c:A ring)`; `a:A`] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO] THEN ASM_REWRITE_TAC[]]);
    (REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    concl th = `ring_carrier(subring_generated c O) = (O:A->bool)`)) THEN
  SUBGOAL_THEN
   `{x | x IN O /\ ~ring_unit (subring_generated c O) x} =
    ideal_generated (subring_generated c O) {q:A}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (O:A->bool)`; `q:A`]
      IDEAL_GENERATED_SING) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        concl th = `ring_carrier(subring_generated c O) = (O:A->bool)`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; ring_divides] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      concl th = `ring_carrier(subring_generated c O) = (O:A->bool)`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN O` THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[ASSUME `(x:A) IN O`; ASSUME `(q:A) IN O`] THEN
    USE_THEN "nu" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(x:A) IN O`)]);
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]);
    (DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated c (O:A->bool)`; `q:A`] FIELD_UNIT) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    concl th = `ring_carrier(subring_generated c O) = (O:A->bool)`)) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN MESON_TAC[])]);;

let FIXED_UNIT_BALL_DVR = prove
 (`!(c:C ring) g G q O.
        O = {x | x IN ring_carrier c /\ g x <= &1 /\ !t. t IN G ==> t x = x} /\
        field c /\ nonarchimedean_absolute_value c g /\
        (!t. t IN G ==> ring_homomorphism(c,c) t) /\
        (!t. t IN G ==> t q = q) /\
        q IN ring_carrier c /\ ~(q = ring_0 c) /\ g q < &1 /\
        (!z. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
             (!t. t IN G ==> t z = z)
             ==> ?n w. w IN ring_carrier c /\ g w = &1 /\
                       ring_mul c (ring_pow c q n) w = z)
        ==> O subring_of c /\ q IN O /\
            DVR(subring_generated c O) /\
            ring_irreducible (subring_generated c O) q /\
            (!x. x IN O
                 ==> (ring_unit (subring_generated c O) x <=> g x = &1)) /\
            (!y. y IN ring_carrier c /\ (!t. t IN G ==> t y = y)
                 ==> ?a b. a IN O /\ b IN O /\ ~(b = ring_0 c) /\
                           ring_mul c b y = a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "fixq")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec"))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `(O:C->bool) subring_of c` (LABEL_TAC "sub") THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC FIXED_UNIT_BALL_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN O
        ==> (ring_unit (subring_generated c O) x <=> (g:C->real) x = &1)`
  (LABEL_TAC "units") THENL
   [EXPAND_TAC "O" THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC FIXED_UNIT_BALL_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:C) IN O` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `O:C->bool`; `q:C`]
    DVR_SUBRING_UNIFORMIZER_DECOMPOSITION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "units" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(q:C) IN O`)]) THEN
      UNDISCH_TAC `(g:C->real) q < &1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(z:C) IN ring_carrier c /\ (g:C->real) z <= &1 /\
      !t. t IN G ==> (t:C->C) z = z`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(z:C) IN O` THEN EXPAND_TAC "O" THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "dec" (MP_TAC o SPEC `z:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `w:C`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(w:C) IN O` ASSUME_TAC THENL
     [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
       [USE_THEN "hom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(t:C->C) z = z /\ (t:C->C) q = q` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun u -> u = `z:C`)) (concl th) &&
            not (can (find_term (fun u -> u = `w:C`)) (concl th))));
          USE_THEN "fixq" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`c:C ring`; `ring_pow c q n:C`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; FIELD_POW_EQ_0] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`q:C`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_pow c q n:C`; `w:C`]) THEN
      ASM_SIMP_TAC[RING_POW];
      USE_THEN "units" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(w:C) IN O`)]) THEN ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_1 c IN (O:C->bool)` ASSUME_TAC THENL
   [USE_THEN "sub" (MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(g:C->real) y <= &1` THENL
   [MAP_EVERY EXISTS_TAC [`y:C`; `ring_1 c:C`] THEN
    ASM_SIMP_TAC[RING_MUL_LID; FIELD_NONTRIVIAL] THEN
    EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value] o
    check (fun th -> concl th = `absolute_value c (g:C->real)`)) THEN
  SUBGOAL_THEN `~(y = ring_0(c:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(g:C->real) y = &0` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~((g:C->real) y <= &1)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_1 c:C`; `ring_inv c y:C`] THEN
  ASM_SIMP_TAC[FIELD_MUL_LINV; FIELD_INV_EQ_0] THEN
  EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_INV] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(g:C->real)(ring_inv c y) * g y = &1 /\ &0 <= g(ring_inv c y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[RING_INV]] THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`] ABSOLUTE_VALUE_1) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `ring_1 c:C = ring_mul c (ring_inv c y) y`
      SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_LINV]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    ASM_CASES_TAC `(g:C->real)(ring_inv c y) <= &1` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&1:real`; `(g:C->real)(ring_inv c y)`; `&1:real`;
                  `(g:C->real) y`]
      REAL_LT_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[]]);;

let ABSOLUTE_VALUE_ROOT_OF_UNITY = prove
 (`!(k:A ring) f z n.
        field k /\ absolute_value k f /\ z IN ring_carrier k /\
        ~(n = 0) /\ ring_pow k z n = ring_1 k
        ==> f z = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->real) z pow n = &1 /\ &0 <= f z` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `z:A`; `n:num`]
        ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      FIRST_ASSUM(MP_TAC o SPEC `z:A` o CONJUNCT1 o
        GEN_REWRITE_RULE I [absolute_value]) THEN
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`(f:A->real) z`; `n:num`] REAL_POW_EQ_1_IMP) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The inertia-fixed integers (R1). By                                       *)
(* PADIC_ALGEBRAIC_CLOSURE_INERTIA_FIXED_VALUE, a nonzero inertia-fixed      *)
(* element of the unit ball is a power of p times an element with g = 1      *)
(* (PADIC_INERTIA_FIXED_POWER_UNIT), and an inertia element fixes the roots  *)
(* of unity of order prime to p, since distinct ones stay distinct modulo    *)
(* the maximal ideal (PADIC_INERTIA_ROOT_OF_UNITY_FIXED). So O, the          *)
(* inertia-fixed unit ball, is a DVR with uniformizer p containing Z_p, its  *)
(* units are the elements with g = 1, the inertia fixes O, and the fixed     *)
(* field of galois_group(O,c) is the field of fractions of O                 *)
(* (PADIC_INERTIA_FIXED_INTEGERS). Conversely an automorphism fixing O is in *)
(* the inertia: every element of the unit ball is in the maximal ideal or    *)
(* congruent to a root of unity of order prime to p (localfield_l2g.ml's     *)
(* PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY), and Galois automorphisms  *)
(* preserve g < 1 (PADIC_INERTIA_FIXED_INTEGERS_GALOIS).                     *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_FIXED_POWER_UNIT = prove
 (`!p (c:C ring) h g.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x))
        ==> ~(ring_of_num c p = ring_0 c) /\ g(ring_of_num c p) < &1 /\
            !z. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
                (!t. t IN group_carrier(galois_group(padic_number_field p,c)
                                         h) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1)
                     ==> t z = z)
                ==> ?n w. w IN ring_carrier c /\ g w = &1 /\
                          ring_mul c (ring_pow c (ring_of_num c p) n) w = z`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:C->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "norm0")
     (CONJUNCTS_THEN2 (LABEL_TAC "ball0") (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c ==> ((g0:C->real) x <= &1 <=> (g:C->real) x <= &1)`
  (LABEL_TAC "ball") THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "ball0" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`)]) THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`)]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `g:C->real`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "integral_element")) (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN `absolute_value c (g0:C->real) /\ absolute_value c (g:C->real)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `g:C->real`]
    ABSOLUTE_VALUE_SAME_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sb")] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_monomorphism(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)` MP_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `ring_of_num c p IN ring_carrier (c:C ring) /\
    ~(ring_of_num c p = ring_0 c) /\
    (g0:C->real)(ring_of_num c p) = inv(&p)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
      MATCH_MP_TAC PADIC_ABSOLUTE_VALUE_P THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [USE_THEN "sb" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1(MATCH_MP th
      (ASSUME `ring_of_num c p IN ring_carrier (c:C ring)`)))]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:C` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "zfix" o check (fun th ->
    is_forall(concl th) &&
    rand(snd(strip_forall(concl th))) = `(t:C->C) z = z`)) THEN
  SUBGOAL_THEN `?m. (g0:C->real) z = &p zpow m` (X_CHOOSE_TAC `m:int`) THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g0:C->real`; `z:C`]
      PADIC_ALGEBRAIC_CLOSURE_INERTIA_FIXED_VALUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      TRY(CONJ_TAC THENL [USE_THEN "norm0" ACCEPT_TAC; ALL_TAC]) THEN
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "zfix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(t:C->C) y IN ring_carrier c` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub c ((t:C->C) y) y IN ring_carrier c`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      USE_THEN "sb" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1(MATCH_MP th
        (ASSUME `ring_sub c ((t:C->C) y) y IN ring_carrier c`)))]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun u -> u = `g0:C->real`)) (concl th) &&
        can (find_term (fun u -> is_const u &&
          fst(dest_const u) = "ring_sub")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ball" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(y:C) IN ring_carrier c`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(num->int->bool)#(num->int->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `--(dedekind_valuation (padic_integer_ring p,padic_number_field p)
           (padic_integer_inclusion p)
           (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
           (q:(num->int->bool)#(num->int->bool)->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(g0:C->real) z`)) THEN
    USE_THEN "norm0" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
      `(q:(num->int->bool)#(num->int->bool)->bool) IN
       ring_carrier(padic_number_field p)`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real) z <= &1` ASSUME_TAC THENL
   [USE_THEN "ball" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(z:C) IN ring_carrier c`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `m <= &0:int` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&p:real`; `&0:int`; `m:int`] REAL_ZPOW_MONO_LT) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_0; REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `(g0:C->real) z <= &1` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_TAC THEN REWRITE_TAC[NOT_IMP] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `--m:int` INT_OF_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[INT_ARITH `&0:int <= --m <=> m <= &0`] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `(g0:C->real) z = inv(&p) pow n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `m:int = --(&n)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `(g0:C->real) z = &p zpow m`)) THEN
  ABBREV_TAC `Q = ring_pow c (ring_of_num c p) n:C` THEN
  SUBGOAL_THEN
   `Q IN ring_carrier c /\ ~(Q = ring_0 (c:C ring)) /\
    (g0:C->real) Q = inv(&p) pow n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `ring_of_num c p:C`; `n:num`]
      ABSOLUTE_VALUE_POW) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `ring_mul c z (ring_inv c Q):C`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul c z (ring_inv c Q) IN ring_carrier (c:C ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c Q (ring_mul c z (ring_inv c Q)) = z:C`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul c z (ring_mul c Q (ring_inv c Q)):C` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_AC; RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real) (ring_mul c z (ring_inv c Q)) = &1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`Q:C`; `ring_mul c z (ring_inv c Q):C`] o
      CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [absolute_value] o
      check (fun th -> concl th = `absolute_value c (g0:C->real)`)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_FIELD `(a:real) = a * x <=> a = &0 \/ x = &1`] THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_INV_EQ_0; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  USE_THEN "sb" (fun th -> REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP th
    (ASSUME `ring_mul c z (ring_inv c Q) IN ring_carrier (c:C ring)`)))]) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_INERTIA_ROOT_OF_UNITY_FIXED = prove
 (`!p (c:C ring) h g t z n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ring_homomorphism(c,c) t /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        z IN ring_carrier c /\ ~(p divides n) /\ ring_pow c z n = ring_1 c
        ==> t z = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ballint") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "inert") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier c /\ ring_pow c w n = ring_1 c
        ==> (g:C->real) w = &1`
  (LABEL_TAC "g1") THENL
   [X_GEN_TAC `w:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `w:C`; `n:num`]
      ABSOLUTE_VALUE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) z IN ring_carrier c /\ ring_pow c (t z) n = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:C`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element (padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) z /\
    integral_element (padic_integer_ring p,c)
      (h o padic_integer_inclusion p) ((t:C->C) z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ballint" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(z:C) IN ring_carrier c`))]);
      USE_THEN "ballint" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(t:C->C) z IN ring_carrier c`))])] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN USE_THEN "g1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (padic_integer_ring p,c)
          ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p) x} =
    {x | x IN ring_carrier c /\ (g:C->real) x <= &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN ring_carrier c` THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring c {x | x IN ring_carrier c /\ (g:C->real) x <= &1}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal
     (subring_generated c {x | x IN ring_carrier c /\ (g:C->real) x <= &1})
     {x | x IN ring_carrier c /\ g x < &1}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_IMP_LOCAL) THEN
    SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN ring_carrier c` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(g:C->real) x <= &1` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `{}:(C->C)->bool`; `x:C`]
        FIXED_UNIT_BALL_UNIT) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `{x | x IN ring_carrier c /\ (g:C->real) x < &1}`;
                 `n:num`; `(t:C->C) z`; `z:C`]
    PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB]);;

let PADIC_INERTIA_FIXED_INTEGERS = prove
 (`!p (c:C ring) h g O.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ g x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1)
                     ==> t x = x}
        ==> O subring_of c /\
            DVR(subring_generated c O) /\
            (!x. x IN ring_carrier(padic_integer_ring p)
                 ==> h(padic_integer_inclusion p x) IN O) /\
            ring_irreducible (subring_generated c O) (ring_of_num c p) /\
            (!x. x IN O
                 ==> (ring_unit (subring_generated c O) x <=> g x = &1)) /\
            (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1)
                 ==> t IN group_carrier
                          (galois_group(subring_generated c O,c) (\x. x))) /\
            (!y. y IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(subring_generated c O,c) (\x. x))
                      ==> t y = y)
                 ==> ?a b. a IN O /\ b IN O /\ ~(b = ring_0 c) /\
                           ring_mul c b y = a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ballint") (LABEL_TAC "Oeq" o SYM)))))) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  (fun gq -> REWRITE_TAC[gq] THEN
             REMOVE_THEN "Oeq" (LABEL_TAC "Oeq" o REWRITE_RULE[gq])) THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec"))) THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`;
    `{t | t IN group_carrier(galois_group(padic_number_field p,c)
                (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1)}`;
    `ring_of_num c p:C`; `O:C->bool`] FIXED_UNIT_BALL_DVR) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THEN
    GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[th; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "units") (LABEL_TAC "ff")))))) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> t IN group_carrier
                 (galois_group(subring_generated c O,c) (\x. x))`
  (LABEL_TAC "inert") THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(ASSUME
     `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
                (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN BETA_TAC THEN
    USE_THEN "sub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(padic_integer_ring p,padic_number_field p)
       (padic_integer_inclusion p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                  RING_MONOMORPHISM_FRACTIONATE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `padic_integer_inclusion p x IN ring_carrier(padic_number_field p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:((num->int->bool)#(num->int->bool)->bool)->C)
        (padic_integer_inclusion p x) IN ring_carrier c`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(padic_integer_ring p,c)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "ballint" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(h:((num->int->bool)#(num->int->bool)->bool)->C)
          (padic_integer_inclusion p x) IN ring_carrier c`)]) THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `c:C ring`;
        `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p`; `x:num->int->bool`]
        INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[o_THM];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN USE_THEN "ff" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      rand(snd(strip_forall(concl th))) = `(t:C->C) y = y`)) THEN
    USE_THEN "inert" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let PADIC_INERTIA_FIXED_INTEGERS_GALOIS = prove
 (`!p (c:C ring) h g O.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ g x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1)
                     ==> t x = x}
        ==> !t. t IN group_carrier
                      (galois_group(subring_generated c O,c) (\x. x)) <=>
                t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_INTEGERS th) THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ballint") (LABEL_TAC "Oeq" o SYM)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "zp") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "units") (CONJUNCTS_THEN2 (LABEL_TAC "inert")
     (LABEL_TAC "ff"))))))) THEN
  X_GEN_TAC `t:C->C` THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN USE_THEN "inert" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [IN_GALOIS_GROUP] th)) THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
  BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fixO"))) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) IN
    group_carrier(galois_group(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP; o_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:num->int->bool` THEN DISCH_TAC THEN
    USE_THEN "fixO" MATCH_MP_TAC THEN USE_THEN "zp" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  (fun gq -> REWRITE_TAC[gq] THEN RULE_ASSUM_TAC(REWRITE_RULE[gq])) THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:C->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "norm0")
     (CONJUNCTS_THEN2 (LABEL_TAC "ball0") (LABEL_TAC "uniq0"))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c ==> ((g0:C->real) x <= &1 <=> (g:C->real) x <= &1)`
  (LABEL_TAC "ball") THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "ball0" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`)]) THEN
    USE_THEN "ballint" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN `absolute_value c (g0:C->real)` ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `g:C->real`]
    ABSOLUTE_VALUE_SAME_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sb")] THEN
  MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `t:C->C`] UNIQUE_ABSOLUTE_VALUE_ISOMETRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
      check (fun th -> can (find_term (fun u -> u = `padic_number_field p`))
                        (concl th) &&
                       can (find_term (fun u -> u = `t:C->C`)) (concl th) &&
                       not(is_forall(concl th)))) THEN
    SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "iso")] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c ==> (t:C->C) x IN ring_carrier c`
  (LABEL_TAC "tc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c /\ (g:C->real) x < &1
        ==> g(ring_sub c ((t:C->C) x) x) < &1`
  (LABEL_TAC "small") THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) x IN ring_carrier c` ASSUME_TAC THENL
     [USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real)((t:C->C) x) < &1` ASSUME_TAC THENL
     [USE_THEN "sb" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1(MATCH_MP th
        (ASSUME `(t:C->C) x IN ring_carrier c`)))]) THEN
      USE_THEN "iso" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`)]) THEN
      USE_THEN "sb" (fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (ASSUME `(x:C) IN ring_carrier c`))]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_sub] THEN
    TRANS_TAC REAL_LET_TRANS
     `max ((g:C->real)((t:C->C) x)) (g(ring_neg c x))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [nonarchimedean_absolute_value] o
        check (fun th ->
          concl th = `nonarchimedean_absolute_value c (g:C->real)`)) THEN
      ASM_SIMP_TAC[RING_NEG];
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `x:C`] ABSOLUTE_VALUE_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `y:C`]
    PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:C` (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THENL
   [USE_THEN "small" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) z = z` ASSUME_TAC THENL
   [USE_THEN "fixO" MATCH_MP_TAC THEN EXPAND_TAC "O" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z:C`; `n:num`]
        ABSOLUTE_VALUE_ROOT_OF_UNITY) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
      X_GEN_TAC `s:C->C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `g:C->real`; `s:C->C`; `z:C`; `n:num`]
        PADIC_INERTIA_ROOT_OF_UNITY_FIXED) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c ((t:C->C) y) y =
    ring_sub c (t(ring_sub c y z)) (ring_sub c y z)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:C`; `z:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r (a:A) b = ring_sub r (ring_sub r a z) (ring_sub r b z)`) THEN
    ASM_SIMP_TAC[];
    USE_THEN "small" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* A functional calculus on the Cartier side (F). A c-valued functional on s *)
(* is represented by its vector v of values on the basis b, with dual basis  *)
(* l; a Cartier point ph acts on it by sum_y v(y) ph(l y), which for a point *)
(* q of s is the Cartier pairing. The convolution of vectors through the     *)
(* structure constants (l y1 * l y2)(y) is mapped by every Cartier point to  *)
(* the product (CARTIER_PAIRING_CONV_VECTORS, as CARTIER_PAIRING_MUL_RIGHT   *)
(* for points), and the Cartier points separate vectors once there are at    *)
(* least CARD b of them (CARTIER_POINTS_VECTORS_INDEPENDENT,                 *)
(* CARTIER_POINTS_VECTORS_EQ, by FUNCTIONS_INDEPENDENT_DUAL). So the         *)
(* convolution of points of s with vectors is associative and has the counit *)
(* as identity (HOPF_CONV_VECTOR_ASSOC, HOPF_CONV_VECTOR_UNIT), finite       *)
(* convolution products of vectors with values in a subring containing the   *)
(* image of r stay there (CARTIER_PAIRING_PRODUCT_VECTORS), and a vector v   *)
(* with <m,ph> ph(v) = a ph(v) for every Cartier point ph satisfies m*v = a  *)
(* v (HOPF_CONV_VECTOR_EIGEN).                                               *)
(* ------------------------------------------------------------------------- *)

let CARTIER_PAIRING_CONV_VECTORS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph v v'.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        (!y. y IN b ==> v y IN ring_carrier w) /\
        (!y. y IN b ==> v' y IN ring_carrier w)
        ==> ring_sum w b
             (\y. ring_mul w
                   (ring_sum w b (\y1. ring_sum w b
                     (\y2. ring_mul w
                            (u(hopf_conv (r,s,r) (h,(\x. x)) d
                                 (l y1) (l y2) y))
                            (ring_mul w (v y1) (v' y2)))))
                   (ph(l y))) =
            ring_mul w (ring_sum w b (\y. ring_mul w (v y) (ph(l y))))
                       (ring_sum w b (\y. ring_mul w (v' y) (ph(l y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph:(B->A)->W)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. y1 IN b /\ y2 IN b
            ==> hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
                  ((l:B->B->A) y1) (l y2) IN
                group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
                (ph:(B->A)->W)(hopf_conv (r,s,r) (h,(\x. x)) d (l y1) (l y2)) =
                ring_mul w (ph(l y1)) (ph((l:B->B->A) y2))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
        ((l:B->B->A) y1) (l y2) IN
      group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOPF_CONV_DUAL THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                   `ph:(B->A)->W`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w /\
            y IN ring_carrier s`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2 y. y1 IN b /\ y2 IN b /\ y IN b
              ==> (u:A->W)(hopf_conv (r,s,r) (h,(\x. x)) d
                     ((l:B->B->A) y1) (l y2) y) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_conv")) (concl th) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` MP_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DOUBLE_SWAP_FACTOR o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_MUL_SUMS o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_conv")) (concl th) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph:(B->A)->W`;
                 `hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
                    ((l:B->B->A) y1) (l y2)`]
    CARTIER_POINTS_DUAL_BASIS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b c d:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ d IN ring_carrier r
                  ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
                      ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
  ASM_SIMP_TAC[]);;

let CARTIER_POINTS_VECTORS_INDEPENDENT = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l v.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        CARD b <= CARD(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        (!y. y IN b ==> v y IN ring_carrier w) /\
        (!ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                     ((\a. RESTRICTION (ring_carrier s)
                             (\x. ring_mul r a (e x))),u)
              ==> ring_sum w b (\y. ring_mul w (v y) (ph(l y))) = ring_0 w)
        ==> !y. y IN b ==> v y = ring_0 w`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `X = hopf_points (r,cartier_ring (r,s:B ring) (h:A->B) (d,e),w)
         ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),
          (u:A->W))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!ph y. ph IN X /\ y IN b
           ==> (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN
    UNDISCH_TAC `(ph:(B->A)->W) IN X` THEN EXPAND_TAC "X" THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y0:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`w:W ring`; `\(ph:(B->A)->W) (y:B). ph((l:B->B->A) y)`;
                 `X:((B->A)->W)->bool`; `b:B->bool`]
    FUNCTIONS_INDEPENDENT_DUAL) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `c:((B->A)->W)->W` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `c:((B->A)->W)->W`]
      CARTIER_POINTS_INDEPENDENT_DUAL_BASIS) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y0:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((B->A)->W)->W` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w b
     (\y. ring_mul w ((v:B->W) y)
           (ring_sum w X
             (\ph. ring_mul w ((c:((B->A)->W)->W) ph)
                    ((ph:(B->A)->W)((l:B->B->A) y)))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum w b
       (\y. ring_mul w ((v:B->W) y)
             (if y = y0 then ring_1 w else ring_0 w))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w b (\y. if y = y0 then (v:B->W) y0 else ring_0 w)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
        REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[]];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w b
     (\y. ring_sum w X
           (\ph. ring_mul w ((c:((B->A)->W)->W) ph)
                  (ring_mul w ((v:B->W) y) ((ph:(B->A)->W)((l:B->B->A) y)))))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(RING_RULE
     `!r a b c:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r
                  ==> ring_mul r a (ring_mul r b c) =
                      ring_mul r b (ring_mul r a c)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `ph:(B->A)->W` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

let CARTIER_POINTS_VECTORS_EQ = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l v v'.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        CARD b <= CARD(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        (!y. y IN b ==> v y IN ring_carrier w) /\
        (!y. y IN b ==> v' y IN ring_carrier w) /\
        (!ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                     ((\a. RESTRICTION (ring_carrier s)
                             (\x. ring_mul r a (e x))),u)
              ==> ring_sum w b (\y. ring_mul w (v y) (ph(l y))) =
                  ring_sum w b (\y. ring_mul w (v' y) (ph(l y))))
        ==> !y. y IN b ==> v y = v' y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `\y:B. ring_sub w ((v:B->W) y) (v' y)`]
    CARTIER_POINTS_VECTORS_INDEPENDENT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!y. y IN b ==> (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN
    UNDISCH_TAC
     `(ph:(B->A)->W) IN
      hopf_points (r,cartier_ring (r,s) h (d,e),w)
       ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)` THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sub w (ring_sum w b (\y. ring_mul w ((v:B->W) y)
                                      ((ph:(B->A)->W)((l:B->B->A) y))))
               (ring_sum w b (\y. ring_mul w ((v':B->W) y) (ph(l y))))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM]]);;

let HOPF_CONV_VECTOR_ASSOC = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l q q' v.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        CARD b <= CARD(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        q IN hopf_points (r,s,w) (h,u) /\ q' IN hopf_points (r,s,w) (h,u) /\
        (!y. y IN b ==> v y IN ring_carrier w)
        ==> !y. y IN b
                ==> ring_sum w b (\y1. ring_sum w b
                     (\y2. ring_mul w
                            (u(hopf_conv (r,s,r) (h,(\x. x)) d
                                 (l y1) (l y2) y))
                            (ring_mul w (hopf_conv (r,s,w) (h,u) d q q' y1)
                                        (v y2)))) =
                    ring_sum w b (\y1. ring_sum w b
                     (\y2. ring_mul w
                            (u(hopf_conv (r,s,r) (h,(\x. x)) d
                                 (l y1) (l y2) y))
                            (ring_mul w (q y1)
                              (ring_sum w b (\z1. ring_sum w b
                                (\z2. ring_mul w
                                       (u(hopf_conv (r,s,r) (h,(\x. x)) d
                                            (l z1) (l z2) y2))
                                       (ring_mul w (q' z1) (v z2))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p y. p IN hopf_points (r,s,w) (h:A->B,u:A->W) /\ y IN b
          ==> (p:B->W) y IN ring_carrier w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,w) (h:A->B,u:A->W) d q q' IN hopf_points (r,s,w) (h,u)`
  ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2 y. y1 IN b /\ y2 IN b /\ y IN b
              ==> (u:A->W)(hopf_conv (r,s,r) (h,(\x. x)) d
                     ((l:B->B->A) y1) (l y2) y) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
        ((l:B->B->A) y1) (l y2) IN
      group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
    MP_TAC THENL
     [MATCH_MP_TAC HOPF_CONV_DUAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` MP_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `cv = \(a:B->W) (c:B->W) (y:B).
          ring_sum w b (\y1. ring_sum w b
           (\y2. ring_mul w
                  ((u:A->W)(hopf_conv (r,s,r) (h:A->B,(\x:A. x))
                     (d:B->(B#B->A)->bool) ((l:B->B->A) y1) (l y2) y))
                  (ring_mul w (a y1) (c y2))))` THEN
  SUBGOAL_THEN
   `!a c y. (cv:(B->W)->(B->W)->B->W) a c y IN ring_carrier w`
  ASSUME_TAC THENL [EXPAND_TAC "cv" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c ph. (!y. y IN b ==> (a:B->W) y IN ring_carrier w) /\
             (!y. y IN b ==> (c:B->W) y IN ring_carrier w) /\
             ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                    ((\a. RESTRICTION (ring_carrier s)
                            (\x. ring_mul r a (e x))),u)
             ==> ring_sum w b
                  (\y. ring_mul w ((cv:(B->W)->(B->W)->B->W) a c y)
                                  ((ph:(B->A)->W)(l y))) =
                 ring_mul w (ring_sum w b (\y. ring_mul w (a y) (ph(l y))))
                            (ring_sum w b (\y. ring_mul w (c y) (ph(l y))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "cv" THEN
    MATCH_MP_TAC CARTIER_PAIRING_CONV_VECTORS THEN
    MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`;
                 `(cv:(B->W)->(B->W)->B->W)
                    (hopf_conv (r,s,w) (h:A->B,u:A->W) d q q') v`;
                 `(cv:(B->W)->(B->W)->B->W) q (cv q' v)`]
    CARTIER_POINTS_VECTORS_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `q:B->W`; `q':B->W`]
      CARTIER_PAIRING_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r
                  ==> ring_mul r (ring_mul r a b) c =
                      ring_mul r a (ring_mul r b c)`) THEN
    REWRITE_TAC[RING_SUM];
    EXPAND_TAC "cv" THEN REWRITE_TAC[]]);;

let CARTIER_PAIRING_PRODUCT_VECTORS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ob (f:K->B->W) k.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ob subring_of w /\ (!a. a IN ring_carrier r ==> u a IN ob) /\
        FINITE k /\ (!j y. j IN k /\ y IN b ==> f j y IN ob)
        ==> ?v. (!y. y IN b ==> v y IN ob) /\
                !ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                            ((\a. RESTRICTION (ring_carrier s)
                                    (\x. ring_mul r a (e x))),u)
                     ==> ring_sum w b (\y. ring_mul w (v y) (ph(l y))) =
                         ring_product w k
                          (\j. ring_sum w b
                                (\y. ring_mul w (f j y) (ph(l y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!j y. j IN k /\ y IN b ==> (f:K->B->W) j y IN ob` THEN
  UNDISCH_TAC `FINITE(k:K->bool)` THEN SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `(u:A->W) o (e:B->A)` THEN
    REWRITE_TAC[RING_PRODUCT_CLAUSES; o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [hopf_algebra] o check (fun th ->
          concl th = `hopf_algebra (r,s) (h:A->B) (d,e,i)`)) THEN
      SIMP_TAC[algebra_homomorphism];
      X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                     `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                     `l:B->B->A`; `ph:(B->A)->W`;
                     `RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A))`]
        CARTIER_PAIRING_UNITS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`;
                       `u:A->W`; `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
          HOPF_POINT_GROUP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th);
                                         GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
        REWRITE_TAC[GROUP_ID];
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier s`
       (fun th -> REWRITE_TAC[RESTRICTION; th; o_THM]) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->W` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> concl th = `hopf_algebra (r,s) (h:A->B) (d,e,i)`)) THEN
  SUBGOAL_THEN
   `!y1 y2 y. y1 IN b /\ y2 IN b /\ y IN b
              ==> hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
                    ((l:B->B->A) y1) (l y2) y IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
        ((l:B->B->A) y1) (l y2) IN
      group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
    MP_TAC THENL
     [MATCH_MP_TAC HOPF_CONV_DUAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` MP_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:B. ring_sum w b (\y1. ring_sum w b
           (\y2. ring_mul w
                  ((u:A->W)(hopf_conv (r,s,r) (h:A->B,(\x:A. x))
                     (d:B->(B#B->A)->bool) ((l:B->B->A) y1) (l y2) y))
                  (ring_mul w ((v:B->W) y1) ((f:K->B->W) j y2))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_INSERT]];
    X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `v:B->W`;
                   `(f:K->B->W) j`] CARTIER_PAIRING_CONV_VECTORS) THEN
    SUBGOAL_THEN `(ob:W->bool) SUBSET ring_carrier w` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (fun th -> concl th = `(ob:W->bool) SUBSET ring_carrier w`)) THEN
      ASM_SIMP_TAC[IN_INSERT];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[RING_SUM; RING_PRODUCT]]);;

let HOPF_CONV_VECTOR_EIGEN = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l m v a.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        CARD b <= CARD(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        m IN hopf_points (r,s,w) (h,u) /\
        (!y. y IN b ==> v y IN ring_carrier w) /\ a IN ring_carrier w /\
        (!ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                     ((\a. RESTRICTION (ring_carrier s)
                             (\x. ring_mul r a (e x))),u)
              ==> ring_mul w (ring_sum w b (\y. ring_mul w (m y) (ph(l y))))
                             (ring_sum w b (\y. ring_mul w (v y) (ph(l y)))) =
                  ring_mul w a
                   (ring_sum w b (\y. ring_mul w (v y) (ph(l y)))))
        ==> !y. y IN b
                ==> ring_sum w b (\y1. ring_sum w b
                     (\y2. ring_mul w
                            (u(hopf_conv (r,s,r) (h,(\x. x)) d
                                 (l y1) (l y2) y))
                            (ring_mul w (m y1) (v y2)))) =
                    ring_mul w a (v y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    LABEL_TAC "eig" (last(CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `!y:B. y IN b ==> (m:B->W) y IN ring_carrier w` ASSUME_TAC
  THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    UNDISCH_TAC `(m:B->W) IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`;
                 `\y:B. ring_sum w b (\y1. ring_sum w b
                     (\y2. ring_mul w
                            ((u:A->W)(hopf_conv (r,s,r) (h:A->B,(\x:A. x))
                                 (d:B->(B#B->A)->bool)
                                 ((l:B->B->A) y1) (l y2) y))
                            (ring_mul w ((m:B->W) y1) ((v:B->W) y2))))`;
                 `\y:B. ring_mul w (a:W) ((v:B->W) y)`]
    CARTIER_POINTS_VECTORS_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM];
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN b ==> (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`] CARTIER_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN
    UNDISCH_TAC
     `(ph:(B->A)->W) IN
      hopf_points (r,cartier_ring (r,s) h (d,e),w)
       ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)` THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph:(B->A)->W`; `m:B->W`; `v:B->W`]
    CARTIER_PAIRING_CONV_VECTORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "eig" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
   `(ph:(B->A)->W) IN
    hopf_points (r,cartier_ring (r,s) h (d,e),w)
     ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)`)]) THEN
  MP_TAC(ISPECL [`w:W ring`;
                 `\y:B. ring_mul w ((v:B->W) y)
                         ((ph:(B->A)->W)((l:B->B->A) y))`;
                 `a:W`; `b:B->bool`] RING_SUM_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integral idempotents of the classes modulo the annihilator (E). Let n be  *)
(* a subgroup of the points of s, stable under the Galois group, on which    *)
(* the inertia acts by the cyclotomic exponent chi, and call two Cartier     *)
(* points equivalent when they pair equally with every element of n. The     *)
(* Cartier points are killed by p when the points of s are                   *)
(* (CARTIER_POINTS_POW_EXPONENT), and the inertia fixes the pairing of each  *)
(* Cartier point with every element of n                                     *)
(* (PADIC_INERTIA_CARTIER_PAIRING_FIXED). The annihilator of n is a          *)
(* Galois-stable subgroup of the Cartier points whose cosets are the         *)
(* equivalence classes (CARTIER_POINTS_ANNIHILATOR). On the invariants of    *)
(* the Cartier dual under it (finflat.ml's HOPF_INVARIANTS_QUOTIENT over the *)
(* PID Z_p) the inertia acts trivially on points, so by flatordinary.ml's    *)
(* HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL and flatcases.ml's                *)
(* HOPF_POINTS_REDUCTION_CONGRUENT two inequivalent Cartier points are       *)
(* separated by an inertia-fixed integral functional whose values differ by  *)
(* a unit (PADIC_CARTIER_CLASSES_SEPARATED). A Lagrange product over the     *)
(* points inequivalent to a given ph0, through                               *)
(* CARTIER_PAIRING_PRODUCT_VECTORS with the inertia-fixed unit ball as the   *)
(* subring, then gives an integral inertia-fixed vector E with value 1 on    *)
(* the class of ph0 and 0 on every other point                               *)
(* (PADIC_CARTIER_CLASS_IDEMPOTENT).                                         *)
(* ------------------------------------------------------------------------- *)

let CARTIER_POINTS_POW_EXPONENT = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l n ph.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,s,w) (h,u)) /\
        CARD b <= CARD(hopf_points (r,s,w) (h,u)) /\
        (!q. q IN hopf_points (r,s,w) (h,u)
             ==> group_pow (hopf_point_group (r,s,w) (h,u) (d,e,i)) q n =
                 group_id (hopf_point_group (r,s,w) (h,u) (d,e,i))) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u)
        ==> group_pow
             (hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)
               (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
                dual_module_map (algebra_module (r,s) h) i))
             ph n =
            group_id
             (hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)
               (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
                dual_module_map (algebra_module (r,s) h) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `GD = hopf_point_group (r,cartier_ring (r,s) (h:A->B) (d,e),w:W ring)
          ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),
           u:A->W)
          (cartier_comul (r,s) h,(\ph:B->A. ph (ring_1 s)),
           dual_module_map (algebra_module (r,s) h) (i:B->B))` THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `u:A->W`; `cartier_comul (r,s) (h:A->B)`;
                 `\ph:B->A. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (r,s) (h:A->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `group_pow GD (ph:(B->A)->W) n`;
                 `group_id GD:(B->A)->W`]
    CARTIER_PAIRING_SEPARATES_DUAL_POINTS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `group_pow GD (ph:(B->A)->W) n IN group_carrier GD`
    MP_TAC THENL [MATCH_MP_TAC GROUP_POW; ALL_TAC] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `group_id GD:(B->A)->W IN group_carrier GD`
    MP_TAC THENL [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph:(B->A)->W`; `q:B->W`; `n:num`]
    CARTIER_PAIRING_POW_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph:(B->A)->W`; `q:B->W`; `n:num`]
    CARTIER_PAIRING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph:(B->A)->W`; `q:B->W`]
    CARTIER_PAIRING_UNITS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let PADIC_INERTIA_CARTIER_PAIRING_FIXED = prove
 (`!p (c:C ring) h (g:C->real) (s:B ring) hs d e i b l N chi t ph n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module (padic_integer_ring p)
                         (algebra_module (padic_integer_ring p,s) hs)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (hs(l y x)) y)) /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        N subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN N
               ==> hopf_point_action s t q IN N) /\
        (!t z. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               z IN ring_carrier c /\ ring_pow c z p = ring_1 c
               ==> t z = ring_pow c z (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN N
               ==> hopf_point_action s t q =
                   group_pow (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     q (chi t)) /\
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        ph IN hopf_points (padic_integer_ring p,
                           cartier_ring (padic_integer_ring p,s) hs (d,e),c)
               ((\a. RESTRICTION (ring_carrier s)
                       (\x. ring_mul (padic_integer_ring p) a (e x))),
                h o padic_integer_inclusion p) /\
        n IN N
        ==> ring_sum c b
             (\y. ring_mul c (n y)
                   (hopf_point_action
                     (cartier_ring (padic_integer_ring p,s) hs (d,e)) t ph
                     (l y))) =
            ring_sum c b (\y. ring_mul c (n y) (ph(l y)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_monomorphism(padic_integer_ring p,c) (u:(num->int->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      DISCH_TAC THEN
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`]
        PADIC_INTEGER_RING_EMBEDDED) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
      check (fun th -> concl th =
        `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (u:(num->int->bool)->C))`));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`]
    HOPF_POINT_ACTION_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(N:(B->C)->bool) SUBSET hopf_points (padic_integer_ring p,s,c) (hs,u)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(N:(B->C)->bool) subgroup_of
      hopf_point_group (padic_integer_ring p,s,c) (hs,u) (d,e,i)` THEN
    REWRITE_TAC[subgroup_of] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`] HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n' = hopf_point_action s
          (group_inv(galois_group(padic_integer_ring p,c) u) (t:C->C))
          (n:B->C)` THEN
  SUBGOAL_THEN
   `(n':B->C) IN N /\ hopf_point_action s (t:C->C) n' = n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n'" THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `N:(B->C)->bool`)) (concl th) &&
        not(can (find_term ((=) `chi:(C->C)->num`)) (concl th)) &&
        can (find_term (fun u -> is_const u &&
          fst(dest_const u) = "hopf_point_action")) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_INV];
      MATCH_MP_TAC GROUP_ACTION_RINV THEN
      EXISTS_TAC
       `hopf_points (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (fun th -> concl th =
          `(N:(B->C)->bool) SUBSET
           hopf_points (padic_integer_ring p,s,c) (hs,u)`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `hopf_point_action s (t:C->C) n' = (n:B->C)`)) THEN
  SUBGOAL_THEN
   `(n':B->C) IN hopf_points (padic_integer_ring p,s,c) (hs,u)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
      check (fun th -> concl th =
        `(N:(B->C)->bool) SUBSET
         hopf_points (padic_integer_ring p,s,c) (hs,u)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                 `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                 `n':B->C`; `t:C->C`] CARTIER_PAIRING_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_pow c (ring_sum c b
      (\y. ring_mul c ((n':B->C) y)
            ((ph:(B->num->int->bool)->C)((l:B->B->num->int->bool) y)))) p =
    ring_1 c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `n':B->C`; `p:num`] CARTIER_PAIRING_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`] HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `n':B->C`] CARTIER_PAIRING_UNITS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`t:C->C`;
    `ring_sum c b
      (\y. ring_mul c ((n':B->C) y)
            ((ph:(B->num->int->bool)->C)((l:B->B->num->int->bool) y)))`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `chi:(C->C)->num`)) (concl th) &&
      not(can (find_term ((=) `N:(B->C)->bool`)) (concl th)))) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                 `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                 `n':B->C`; `(chi:(C->C)->num) t`] CARTIER_PAIRING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CARTIER_POINTS_ANNIHILATOR = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l N.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        N SUBSET hopf_points (r,s,w) (h,u) /\
        (!t q. t IN group_carrier(galois_group(r,w) u) /\ q IN N
               ==> hopf_point_action s t q IN N)
        ==> {ph | ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                         ((\a. RESTRICTION (ring_carrier s)
                                 (\x. ring_mul r a (e x))),u) /\
                  !n. n IN N
                      ==> ring_sum w b (\y. ring_mul w (n y) (ph(l y))) =
                          ring_1 w}
            subgroup_of
            hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)
             (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
              dual_module_map (algebra_module (r,s) h) i) /\
            (!t ph. t IN group_carrier(galois_group(r,w) u) /\
                    ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                           ((\a. RESTRICTION (ring_carrier s)
                                   (\x. ring_mul r a (e x))),u) /\
                    (!n. n IN N
                         ==> ring_sum w b (\y. ring_mul w (n y) (ph(l y))) =
                             ring_1 w)
                    ==> !n. n IN N
                            ==> ring_sum w b
                                 (\y. ring_mul w (n y)
                                       (hopf_point_action
                                         (cartier_ring (r,s) h (d,e)) t ph
                                         (l y))) =
                                ring_1 w) /\
            (!ph ph'.
                ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                       ((\a. RESTRICTION (ring_carrier s)
                               (\x. ring_mul r a (e x))),u) /\
                ph' IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                        ((\a. RESTRICTION (ring_carrier s)
                                (\x. ring_mul r a (e x))),u)
                ==> ((!n. n IN N
                          ==> ring_sum w b
                               (\y. ring_mul w (n y)
                                     (hopf_conv
                                       (r,cartier_ring (r,s) h (d,e),w)
                                       ((\a. RESTRICTION (ring_carrier s)
                                               (\x. ring_mul r a (e x))),u)
                                       (cartier_comul (r,s) h)
                                       (RESTRICTION
                                         (ring_carrier
                                           (cartier_ring (r,s) h (d,e)))
                                         (ph' o
                                          dual_module_map
                                           (algebra_module (r,s) h) i))
                                       ph (l y))) =
                              ring_1 w) <=>
                     (!n. n IN N
                          ==> ring_sum w b (\y. ring_mul w (n y) (ph(l y))) =
                              ring_sum w b
                               (\y. ring_mul w (n y) (ph'(l y))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `GD = hopf_point_group (r,cartier_ring (r,s) (h:A->B) (d,e),w:W ring)
          ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),
           u:A->W)
          (cartier_comul (r,s) h,(\ph:B->A. ph (ring_1 s)),
           dual_module_map (algebra_module (r,s) h) (i:B->B))` THEN
  ABBREV_TAC
   `X = hopf_points (r,cartier_ring (r,s) (h:A->B) (d,e),w:W ring)
         ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),
          u:A->W)` THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `u:A->W`; `cartier_comul (r,s) (h:A->B)`;
                 `\ph:B->A. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (r,s) (h:A->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "carr") (CONJUNCTS_THEN2
   (LABEL_TAC "gid") (CONJUNCTS_THEN2
    (LABEL_TAC "ginv" o GEN_ALL o BETA_RULE o C AP_THM `ph:(B->A)->W`)
    (LABEL_TAC "gmul" o GEN_ALL o C AP_THM `ph':(B->A)->W` o
     C AP_THM `ph:(B->A)->W`)))) THEN
  USE_THEN "ginv" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "gmul" (fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `group_id GD IN (X:((B->A)->W)->bool) /\
    (!ph. ph IN X ==> group_inv GD ph IN X) /\
    (!ph ph'. ph IN X /\ ph' IN X ==> group_mul GD ph ph' IN X)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "carr" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph ph' q.
      ph IN X /\ ph' IN X /\ q IN hopf_points (r,s,w) (h:A->B,u:A->W)
      ==> ring_sum w b
           (\y. ring_mul w (q y) (group_mul GD ph ph' ((l:B->B->A) y))) =
          ring_mul w (ring_sum w b (\y. ring_mul w (q y) (ph(l y))))
                     (ring_sum w b (\y. ring_mul w (q y) (ph'(l y))))`
  (LABEL_TAC "mulL") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gmul" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CARTIER_PAIRING_MUL_LEFT THEN
    EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN hopf_points (r,s,w) (h:A->B,u:A->W)
        ==> ring_sum w b
             (\y. ring_mul w (q y)
                   ((group_id GD:(B->A)->W) ((l:B->B->A) y))) =
            ring_1 w`
  (LABEL_TAC "unitD") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gid" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `group_id GD:(B->A)->W`; `q:B->W`]
      CARTIER_PAIRING_UNITS) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `X:((B->A)->W)->bool` &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph q. ph IN X /\ q IN hopf_points (r,s,w) (h:A->B,u:A->W)
           ==> ring_mul w
                (ring_sum w b
                  (\y. ring_mul w (q y)
                        (group_inv GD (ph:(B->A)->W) ((l:B->B->A) y))))
                (ring_sum w b (\y. ring_mul w (q y) (ph(l y)))) =
               ring_1 w`
  (LABEL_TAC "invD") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mulL" (MP_TAC o SPECL
     [`group_inv GD (ph:(B->A)->W)`; `ph:(B->A)->W`; `q:B->W`]) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `X:((B->A)->W)->bool` &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `group_mul GD (group_inv GD ph) ph = group_id GD:(B->A)->W`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_MUL_LINV THEN USE_THEN "carr" SUBST1_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "unitD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "gid" (K ALL_TAC) THEN REMOVE_THEN "ginv" (K ALL_TAC) THEN
  REMOVE_THEN "gmul" (K ALL_TAC) THEN
  SUBGOAL_THEN `!n:B->W. n IN N ==> n IN hopf_points (r,s,w) (h:A->B,u:A->W)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
      concl th = `(N:(B->W)->bool) SUBSET hopf_points (r,s,w) (h:A->B,u:A->W)`))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    USE_THEN "carr" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "unitD" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `ph:(B->A)->W` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `n:B->W` THEN DISCH_TAC THEN
      USE_THEN "invD" (MP_TAC o SPECL [`ph:(B->A)->W`; `n:B->W`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sum w b (\y. ring_mul w ((n:B->W) y)
                          ((ph:(B->A)->W)((l:B->B->A) y))) = ring_1 w`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[RING_MUL_RID; RING_SUM]];
      MAP_EVERY X_GEN_TAC [`ph:(B->A)->W`; `ph':(B->A)->W`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `n:B->W` THEN DISCH_TAC THEN
      USE_THEN "mulL" (MP_TAC o SPECL
        [`ph:(B->A)->W`; `ph':(B->A)->W`; `n:B->W`]) THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_1]];
    MAP_EVERY X_GEN_TAC [`t:W->W`; `ph:(B->A)->W`] THEN STRIP_TAC THEN
    X_GEN_TAC `n:B->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(w,w) (t:W->W)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
        check (fun th -> concl th =
          `(t:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`));
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`]
      HOPF_POINT_ACTION_GROUP_ACTION) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra] o
        check (fun th -> concl th = `hopf_algebra (r,s) (h:A->B) (d,e,i)`));
      DISCH_TAC] THEN
    ABBREV_TAC
     `n' = hopf_point_action s
            (group_inv(galois_group(r,w) (u:A->W)) (t:W->W)) (n:B->W)` THEN
    SUBGOAL_THEN `(n':B->W) IN N /\ hopf_point_action s (t:W->W) n' = n`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "n'" THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `N:(B->W)->bool`)) (concl th) &&
          can (find_term (fun u -> is_const u &&
            fst(dest_const u) = "hopf_point_action")) (concl th))) THEN
        ASM_SIMP_TAC[GROUP_INV];
        MATCH_MP_TAC GROUP_ACTION_RINV THEN
        EXISTS_TAC `hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `hopf_point_action s (t:W->W) n' = (n:B->W)`)) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `n':B->W`; `t:W->W`]
      CARTIER_PAIRING_GALOIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `X:((B->A)->W)->bool` &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`ph:(B->A)->W`; `ph':(B->A)->W`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n:B->W. n IN N
        ==> (ring_sum w b
              (\y. ring_mul w (n y)
                    (group_mul GD (group_inv GD ph') ph ((l:B->B->A) y))) =
             ring_1 w <=>
             ring_sum w b (\y. ring_mul w (n y) ((ph:(B->A)->W) (l y))) =
             ring_sum w b (\y. ring_mul w (n y) (ph' (l y))))`
    (LABEL_TAC "pw") THENL
     [X_GEN_TAC `n:B->W` THEN DISCH_TAC THEN
      USE_THEN "mulL" (MP_TAC o SPECL
        [`group_inv GD (ph':(B->A)->W)`; `ph:(B->A)->W`; `n:B->W`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "invD" (MP_TAC o SPECL [`ph':(B->A)->W`; `n:B->W`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> p ==> (q <=> r)`) THEN
      DISCH_TAC THEN EQ_TAC THENL
       [UNDISCH_TAC
         `ring_mul w
           (ring_sum w b
             (\y. ring_mul w ((n:B->W) y)
                   (group_inv GD (ph':(B->A)->W) ((l:B->B->A) y))))
           (ring_sum w b (\y. ring_mul w (n y) (ph' (l y)))) = ring_1 w` THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b c:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                      c IN ring_carrier r
                      ==> ring_mul r a c = ring_1 r
                          ==> ring_mul r a b = ring_1 r ==> b = c`) THEN
        REWRITE_TAC[RING_SUM];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:B->W` THEN DISCH_TAC THENL
     [USE_THEN "pw" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(n:B->W) IN N`))]);
      USE_THEN "pw" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(n:B->W) IN N`)])] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let PADIC_CARTIER_CLASSES_SEPARATED = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b l N chi ph0 ph1.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module (padic_integer_ring p)
                         (algebra_module (padic_integer_ring p,s) hs)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (hs(l y x)) y)) /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        N subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN N
               ==> hopf_point_action s t q IN N) /\
        (!t z. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               z IN ring_carrier c /\ ring_pow c z p = ring_1 c
               ==> t z = ring_pow c z (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN N
               ==> hopf_point_action s t q =
                   group_pow (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     q (chi t)) /\
        ph0 IN hopf_points (padic_integer_ring p,
                            cartier_ring (padic_integer_ring p,s) hs (d,e),c)
                ((\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a (e x))),
                 h o padic_integer_inclusion p) /\
        ph1 IN hopf_points (padic_integer_ring p,
                            cartier_ring (padic_integer_ring p,s) hs (d,e),c)
                ((\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a (e x))),
                 h o padic_integer_inclusion p) /\
        ~(!n. n IN N
              ==> ring_sum c b (\y. ring_mul c (n y) (ph1(l y))) =
                  ring_sum c b (\y. ring_mul c (n y) (ph0(l y))))
        ==> ?f. f IN group_carrier(FST(dual_module (padic_integer_ring p)
                       (algebra_module (padic_integer_ring p,s) hs))) /\
                (!ph ph'.
                   ph IN hopf_points (padic_integer_ring p,
                          cartier_ring (padic_integer_ring p,s) hs (d,e),c)
                         ((\a. RESTRICTION (ring_carrier s)
                                 (\x. ring_mul (padic_integer_ring p) a
                                        (e x))),
                          h o padic_integer_inclusion p) /\
                   ph' IN hopf_points (padic_integer_ring p,
                          cartier_ring (padic_integer_ring p,s) hs (d,e),c)
                         ((\a. RESTRICTION (ring_carrier s)
                                 (\x. ring_mul (padic_integer_ring p) a
                                        (e x))),
                          h o padic_integer_inclusion p) /\
                   (!n. n IN N
                        ==> ring_sum c b (\y. ring_mul c (n y) (ph(l y))) =
                            ring_sum c b (\y. ring_mul c (n y) (ph'(l y))))
                   ==> ph f = ph' f) /\
                (!ph. ph IN hopf_points (padic_integer_ring p,
                          cartier_ring (padic_integer_ring p,s) hs (d,e),c)
                         ((\a. RESTRICTION (ring_carrier s)
                                 (\x. ring_mul (padic_integer_ring p) a
                                        (e x))),
                          h o padic_integer_inclusion p)
                      ==> g(ph f) <= &1 /\
                          !t. t IN group_carrier
                                    (galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                              (!y. y IN ring_carrier c /\ g y <= &1
                                   ==> g(ring_sub c (t y) y) < &1)
                              ==> t(ph f) = ph f) /\
                g(ring_sub c (ph0 f) (ph1 f)) = &1`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c) u)
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  ~(b = ring_0(padic_integer_ring p)) /\
                  ring_mul c (u b) y = (u:(num->int->bool)->C) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
      FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c0:(B->num->int->bool)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `c0:(B->num->int->bool)->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`;
                 `c0:(B->num->int->bool)->bool`] HOPF_POINTS_SEPARATE_CHAR_0)
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `X = hopf_points (padic_integer_ring p,
                     cartier_ring (padic_integer_ring p,s)
                       (hs:(num->int->bool)->B) (d,e),c:C ring)
         ((\a. RESTRICTION (ring_carrier s)
                 (\x. ring_mul (padic_integer_ring p) a
                        ((e:B->num->int->bool) x))),
          u:(num->int->bool)->C)` THEN
  SUBGOAL_THEN
   `(N:(B->C)->bool) SUBSET hopf_points (padic_integer_ring p,s,c) (hs,u)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(N:(B->C)->bool) subgroup_of
      hopf_point_group (padic_integer_ring p,s,c) (hs,u) (d,e,i)` THEN
    REWRITE_TAC[subgroup_of] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`] HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`; `l:B->B->num->int->bool`;
                 `N:(B->C)->bool`] CARTIER_POINTS_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Np = {ph | ph IN X /\
               !n. n IN N
                   ==> ring_sum c b
                        (\y. ring_mul c ((n:B->C) y)
                          ((ph:(B->num->int->bool)->C)
                            ((l:B->B->num->int->bool) y))) =
                       ring_1 c}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Npgal")
   (LABEL_TAC "cls"))) THEN
  SUBGOAL_THEN
   `!t ph. t IN group_carrier(galois_group(padic_integer_ring p,c)
                               (u:(num->int->bool)->C)) /\
           ph IN Np
           ==> hopf_point_action
                (cartier_ring (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e)) t ph IN Np`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "Np" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "X" THEN MATCH_MP_TAC HOPF_POINT_ACTION THEN
      ASM_REWRITE_TAC[];
      USE_THEN "Npgal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`;
                 `Np:((B->num->int->bool)->C)->bool`]
    HOPF_INVARIANTS_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Inv = hopf_invariants (padic_integer_ring p,
            cartier_ring (padic_integer_ring p,s)
              (hs:(num->int->bool)->B) (d,e),c:C ring)
           ((\a. RESTRICTION (ring_carrier s)
                   (\x. ring_mul (padic_integer_ring p) a
                          ((e:B->num->int->bool) x))),
            u:(num->int->bool)->C)
           (cartier_comul (padic_integer_ring p,s) hs) Np` THEN
  DISCH_THEN(X_CHOOSE_THEN
    `d':(B->num->int->bool)->((B->num->int->bool)#(B->num->int->bool)->
                               num->int->bool)->bool` MP_TAC) THEN
  ABBREV_TAC
   `GD = hopf_point_group (padic_integer_ring p,
          cartier_ring (padic_integer_ring p,s)
            (hs:(num->int->bool)->B) (d,e),c:C ring)
          ((\a. RESTRICTION (ring_carrier s)
                  (\x. ring_mul (padic_integer_ring p) a
                         ((e:B->num->int->bool) x))),
           u:(num->int->bool)->C)
          (cartier_comul (padic_integer_ring p,s) hs,
           (\ph:B->num->int->bool. ph (ring_1 s)),
           dual_module_map (algebra_module (padic_integer_ring p,s) hs)
             (i:B->B))` THEN
  ABBREV_TAC
   `GD' = hopf_point_group (padic_integer_ring p,
          subring_generated (cartier_ring (padic_integer_ring p,s)
            (hs:(num->int->bool)->B) (d,e)) Inv,c:C ring)
          ((\a. RESTRICTION (ring_carrier s)
                  (\x. ring_mul (padic_integer_ring p) a
                         ((e:B->num->int->bool) x))),
           u:(num->int->bool)->C)
          (d':(B->num->int->bool)->((B->num->int->bool)#(B->num->int->bool)->
                                     num->int->bool)->bool,
           (\ph:B->num->int->bool. ph (ring_1 s)),
           dual_module_map (algebra_module (padic_integer_ring p,s) hs)
             (i:B->B))` THEN
  ABBREV_TAC
   `X' = hopf_points (padic_integer_ring p,
          subring_generated (cartier_ring (padic_integer_ring p,s)
            (hs:(num->int->bool)->B) (d,e)) Inv,c:C ring)
          ((\a. RESTRICTION (ring_carrier s)
                  (\x. ring_mul (padic_integer_ring p) a
                         ((e:B->num->int->bool) x))),
           u:(num->int->bool)->C)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "epi") (CONJUNCTS_THEN2 (LABEL_TAC "ker")
      (LABEL_TAC "equi"))))))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`;
                 `c0:(B->num->int->bool)->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `X:((B->num->int->bool)->C)->bool` &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let ginv1 = GEN_ALL(BETA_RULE(AP_THM (el 2 ths)
                  `ph:(B->num->int->bool)->C`))
    and gmul1 = GEN_ALL(AP_THM (AP_THM (el 3 ths)
                  `ph:(B->num->int->bool)->C`) `ph':(B->num->int->bool)->C`) in
    LABEL_TAC "carr" (el 0 ths) THEN
    REMOVE_THEN "cls" (LABEL_TAC "cls" o REWRITE_RULE[GSYM ginv1; GSYM gmul1]))
  THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `subring_generated (cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)) Inv`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `d':(B->num->int->bool)->((B->num->int->bool)#
                      (B->num->int->bool)->num->int->bool)->bool`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "carr'" o CONJUNCT1) THEN
  USE_THEN "carr" (SUBST_ALL_TAC o SYM) THEN
  USE_THEN "carr'" (SUBST_ALL_TAC o SYM) THEN
  USE_THEN "epi" (LABEL_TAC "hom" o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `!x y:(B->num->int->bool)->C.
       x IN group_carrier GD' /\ y IN group_carrier GD'
       ==> (y = x <=> group_mul GD' (group_inv GD' x) y = group_id GD')`
  (LABEL_TAC "galg") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`GD':((B->num->int->bool)->C) group`;
                   `group_inv GD' (x:(B->num->int->bool)->C)`;
                   `y:(B->num->int->bool)->C`] GROUP_LINV_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(B->num->int->bool)->C.
       x IN group_carrier GD ==> RESTRICTION Inv x IN group_carrier GD'`
  (LABEL_TAC "hommem") THENL
   [USE_THEN "hom" (fun th -> REWRITE_TAC[REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
      (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k k'. k IN group_carrier GD /\ k' IN group_carrier GD
           ==> (RESTRICTION Inv k = RESTRICTION Inv k' <=>
                !n. n IN N
                    ==> ring_sum c b
                         (\y. ring_mul c ((n:B->C) y)
                               ((k:(B->num->int->bool)->C)
                                 ((l:B->B->num->int->bool) y))) =
                        ring_sum c b (\y. ring_mul c (n y) (k' (l y))))`
  (LABEL_TAC "resteq") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv GD (k':(B->num->int->bool)->C) IN group_carrier GD /\
      group_mul GD (group_inv GD k') (k:(B->num->int->bool)->C) IN
      group_carrier GD`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul GD (group_inv GD k') (k:(B->num->int->bool)->C) IN Np` THEN
    CONJ_TAC THENL
     [USE_THEN "ker" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hom" (fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th;
                     MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
      USE_THEN "galg" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `Np:((B->num->int->bool)->C)->bool` &&
        can (find_term ((=) `N:(B->C)->bool`)) (lhs(concl th)))) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cls" (MP_TAC o SPECL
        [`k:(B->num->int->bool)->C`; `k':(B->num->int->bool)->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (u:(num->int->bool)->C)) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          k IN group_carrier GD
          ==> hopf_point_action
                (cartier_ring (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e)) t k IN group_carrier GD /\
              RESTRICTION Inv
               (hopf_point_action
                 (cartier_ring (padic_integer_ring p,s) hs (d,e)) t k) =
              RESTRICTION Inv (k:(B->num->int->bool)->C)`
  (LABEL_TAC "rfix") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `group_carrier GD:((B->num->int->bool)->C)->bool` &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
      MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    USE_THEN "resteq" (MP_TAC o SPECL
     [`hopf_point_action (cartier_ring (padic_integer_ring p,s)
         (hs:(num->int->bool)->B) (d,e)) t (k:(B->num->int->bool)->C)`;
      `k:(B->num->int->bool)->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `n:B->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `N:(B->C)->bool`;
                   `chi:(C->C)->num`; `t:C->C`;
                   `k:(B->num->int->bool)->C`; `n:B->C`]
      PADIC_INERTIA_CARTIER_PAIRING_FIXED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:(B->num->int->bool)->C.
       k IN group_carrier GD ==> group_pow GD k p = group_id GD`
  (LABEL_TAC "rpow0") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `p:num`;
                   `k:(B->num->int->bool)->C`]
      CARTIER_POINTS_POW_EXPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:(B->num->int->bool)->C.
       k IN group_carrier GD
       ==> group_pow GD' (RESTRICTION Inv k) p = group_id GD'`
  (LABEL_TAC "rpow") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    USE_THEN "rpow0" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [group_homomorphism] th))]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Inv subring_of cartier_ring (padic_integer_ring p,s)
                     (hs:(num->int->bool)->B) (d,e)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) = `Inv:(B->num->int->bool)->bool`)) THEN
    MP_TAC(ISPECL [`padic_integer_ring p`;
                   `cartier_ring (padic_integer_ring p,s)
                      (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                   `\a. RESTRICTION (ring_carrier s)
                          (\x. ring_mul (padic_integer_ring p) a
                                 ((e:B->num->int->bool) x))`;
                   `u:(num->int->bool)->C`;
                   `cartier_comul (padic_integer_ring p,s)
                      (hs:(num->int->bool)->B)`;
                   `\ph:B->num->int->bool. ph (ring_1 s)`;
                   `dual_module_map (algebra_module (padic_integer_ring p,s)
                      (hs:(num->int->bool)->B)) (i:B->B)`;
                   `Np:((B->num->int->bool)->C)->bool`]
      HOPF_INVARIANTS_SUBRING) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
      is_comb(concl th) &&
      can (find_term ((=) `Np:((B->num->int->bool)->C)->bool`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "subgroup_of")) (concl th))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) = `group_carrier GD:((B->num->int->bool)->C)->bool` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) = `GD:((B->num->int->bool)->C) group`));
    ALL_TAC] THEN
  ABBREV_TAC
   `q = group_div GD' (RESTRICTION Inv (ph0:(B->num->int->bool)->C))
                      (RESTRICTION Inv ph1)` THEN
  SUBGOAL_THEN
   `q IN group_carrier GD' /\
    RESTRICTION Inv (group_div GD (ph0:(B->num->int->bool)->C) ph1) = q /\
    ~(q = group_id GD')`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_SIMP_TAC[];
      USE_THEN "hom" (fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]);
      ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN
      USE_THEN "resteq" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && is_forall(rand(concl th)))) THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
      AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC EQ_SYM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?f. f IN Inv /\
        ~((g:C->real)
           (ring_sub c ((ph0:(B->num->int->bool)->C) f) (ph1 f)) < &1)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(!f. f IN Inv
            ==> (g:C->real)
                 (ring_sub c ((ph0:(B->num->int->bool)->C) f) (ph1 f)) < &1)`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B->num->int->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `f:B->num->int->bool` THEN ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(q = group_id GD':(B->num->int->bool)->C)`)) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`;
                   `subring_generated (cartier_ring (padic_integer_ring p,s)
                      (hs:(num->int->bool)->B) (d,e)) Inv`;
                   `\a. RESTRICTION (ring_carrier s)
                          (\x. ring_mul (padic_integer_ring p) a
                                 ((e:B->num->int->bool) x))`]
      FINITE_FLAT_ALGEBRA_PID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `b':(B->num->int->bool)->bool`
        STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (u:(num->int->bool)->C)) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1)
          ==> hopf_point_action
               (subring_generated (cartier_ring (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e)) Inv) t q = q`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `RESTRICTION Inv (group_div GD
                      (ph0:(B->num->int->bool)->C) ph1) = q`)) THEN
      USE_THEN "equi" (MP_TAC o SPECL
       [`t:C->C`; `group_div GD (ph0:(B->num->int->bool)->C) ph1`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_DIV];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "rfix" (MP_TAC o SPECL
       [`t:C->C`; `group_div GD (ph0:(B->num->int->bool)->C) ph1`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow GD' q p = group_id GD':(B->num->int->bool)->C`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `RESTRICTION Inv (group_div GD
                      (ph0:(B->num->int->bool)->C) ph1) = q`)) THEN
      USE_THEN "rpow" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier
                (subring_generated (cartier_ring (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e)) Inv)
          ==> (g:C->real)(ring_sub c (q x) (u(x(ring_1 s)))) < &1`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_carrier
         (subring_generated (cartier_ring (padic_integer_ring p,s)
           (hs:(num->int->bool)->B) (d,e)) Inv) = Inv`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{x | x IN ring_carrier c /\ (g:C->real) x <= &1} subring_of c`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`c:C ring`; `g:C->real`]
          NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
        ASM_SIMP_TAC[valuation_subring];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!z. integral_element (padic_integer_ring p,c) u z
            ==> z IN ring_carrier c /\ (g:C->real) z <= &1`
      ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        SUBGOAL_THEN `(z:C) IN ring_carrier c` ASSUME_TAC THENL
         [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(z:C) IN ring_carrier c`)]) o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "integral_element")) (concl th) &&
            can (find_term ((=) `g:C->real`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`padic_integer_ring p`;
                     `subring_generated (cartier_ring (padic_integer_ring p,s)
                        (hs:(num->int->bool)->B) (d,e)) Inv`; `c:C ring`;
                     `\a. RESTRICTION (ring_carrier s)
                            (\x. ring_mul (padic_integer_ring p) a
                                   ((e:B->num->int->bool) x))`;
                     `u:(num->int->bool)->C`;
                     `d':(B->num->int->bool)->((B->num->int->bool)#
                          (B->num->int->bool)->num->int->bool)->bool`;
                     `\ph:B->num->int->bool. ph (ring_1 s)`;
                     `dual_module_map (algebra_module (padic_integer_ring p,s)
                        (hs:(num->int->bool)->B)) (i:B->B)`;
                     `{x | x IN ring_carrier c /\ (g:C->real) x <= &1}`;
                     `{x | x IN ring_carrier c /\ (g:C->real) x < &1}`;
                     `RESTRICTION Inv (ph0:(B->num->int->bool)->C)`;
                     `RESTRICTION Inv (ph1:(B->num->int->bool)->C)`]
        HOPF_POINTS_REDUCTION_CONGRUENT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
          X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY X_GEN_TAC [`f:(B->num->int->bool)->C`;
                               `x:B->num->int->bool`] THEN
          STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
          EXISTS_TAC
           `subring_generated (cartier_ring (padic_integer_ring p,s)
              (hs:(num->int->bool)->B) (d,e)) Inv` THEN
          EXISTS_TAC
           `\a. RESTRICTION (ring_carrier s)
                  (\x. ring_mul (padic_integer_ring p) a
                         ((e:B->num->int->bool) x))` THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
           `(f:(B->num->int->bool)->C) IN group_carrier GD'` THEN
          FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) &&
            rhs(concl th) =
              `group_carrier GD':((B->num->int->bool)->C)->bool` &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
          SIMP_TAC[IN_HOPF_POINTS];
          MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
          MATCH_MP_TAC NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `x:B->num->int->bool` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
          SUBGOAL_THEN
           `(x:B->num->int->bool) IN
            ring_carrier(cartier_ring (padic_integer_ring p,s)
              (hs:(num->int->bool)->B) (d,e))`
          ASSUME_TAC THENL
           [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of] o
              check (fun th -> concl th =
                `Inv subring_of cartier_ring (padic_integer_ring p,s)
                                  (hs:(num->int->bool)->B) (d,e)`)) THEN
            REWRITE_TAC[SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_homomorphism(cartier_ring (padic_integer_ring p,s)
              (hs:(num->int->bool)->B) (d,e),c)
              (ph0:(B->num->int->bool)->C) /\
            ring_homomorphism(cartier_ring (padic_integer_ring p,s) hs (d,e),c)
              (ph1:(B->num->int->bool)->C)`
          STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC `(ph0:(B->num->int->bool)->C) IN group_carrier GD` THEN
            UNDISCH_TAC `(ph1:(B->num->int->bool)->C) IN group_carrier GD` THEN
            FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
              is_eq(concl th) &&
              rhs(concl th) =
                `group_carrier GD:((B->num->int->bool)->C)->bool` &&
              can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
            SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
            ALL_TAC] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN
            MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
            EXISTS_TAC `cartier_ring (padic_integer_ring p,s)
                          (hs:(num->int->bool)->B) (d,e)` THEN
            ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[]]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`padic_integer_ring p`;
                     `subring_generated (cartier_ring (padic_integer_ring p,s)
                        (hs:(num->int->bool)->B) (d,e)) Inv`; `c:C ring`;
                     `\a. RESTRICTION (ring_carrier s)
                            (\x. ring_mul (padic_integer_ring p) a
                                   ((e:B->num->int->bool) x))`;
                     `u:(num->int->bool)->C`;
                     `d':(B->num->int->bool)->((B->num->int->bool)#
                          (B->num->int->bool)->num->int->bool)->bool`;
                     `\ph:B->num->int->bool. ph (ring_1 s)`;
                     `dual_module_map (algebra_module (padic_integer_ring p,s)
                        (hs:(num->int->bool)->B)) (i:B->B)`]
        HOPF_POINT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        let ths = CONJUNCTS th in
        let ginv1 = GEN_ALL(BETA_RULE(AP_THM (el 1 ths)
                      `ph:(B->num->int->bool)->C`))
        and gmul1 = GEN_ALL(AP_THM (AP_THM (el 2 ths)
                      `ph:(B->num->int->bool)->C`)
                      `ph':(B->num->int->bool)->C`) in
        REWRITE_TAC[GSYM ginv1; GSYM gmul1]) THEN
      REWRITE_TAC[GSYM group_div] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[];
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `g:C->real`;
                     `subring_generated (cartier_ring (padic_integer_ring p,s)
                        (hs:(num->int->bool)->B) (d,e)) Inv`;
                     `\a. RESTRICTION (ring_carrier s)
                            (\x. ring_mul (padic_integer_ring p) a
                                   ((e:B->num->int->bool) x))`;
                     `d':(B->num->int->bool)->((B->num->int->bool)#
                          (B->num->int->bool)->num->int->bool)->bool`;
                     `\ph:B->num->int->bool. ph (ring_1 s)`;
                     `dual_module_map (algebra_module (padic_integer_ring p,s)
                        (hs:(num->int->bool)->B)) (i:B->B)`;
                     `b':(B->num->int->bool)->bool`; `q:(B->num->int->bool)->C`;
                     `1`] HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[EXP_1]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->num->int->bool) IN
    ring_carrier(cartier_ring (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of] o
      check (fun th -> concl th =
        `Inv subring_of cartier_ring (padic_integer_ring p,s)
                          (hs:(num->int->bool)->B) (d,e)`)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph:(B->num->int->bool)->C.
       ph IN group_carrier GD
       ==> ph f IN ring_carrier c /\ (g:C->real)(ph f) <= &1`
  (LABEL_TAC "fval") THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `integral_element (padic_integer_ring p,c) u
       ((ph:(B->num->int->bool)->C) f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
      EXISTS_TAC `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)` THEN
      EXISTS_TAC
       `\a. RESTRICTION (ring_carrier s)
              (\x. ring_mul (padic_integer_ring p) a
                     ((e:B->num->int->bool) x))` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(ph:(B->num->int->bool)->C) IN group_carrier GD` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `group_carrier GD:((B->num->int->bool)->C)->bool` &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
      SIMP_TAC[IN_HOPF_POINTS];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ph:(B->num->int->bool)->C) f IN ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(ph:(B->num->int->bool)->C) f IN ring_carrier c`)]) o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "integral_element")) (concl th) &&
        can (find_term ((=) `g:C->real`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `f:B->num->int->bool` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                   `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`] CARTIER_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`ph:(B->num->int->bool)->C`;
                         `ph':(B->num->int->bool)->C`] THEN
    STRIP_TAC THEN
    USE_THEN "resteq" (MP_TAC o SPECL
     [`ph:(B->num->int->bool)->C`; `ph':(B->num->int->bool)->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `f:B->num->int->bool`) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "fval" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(ph:(B->num->int->bool)->C) IN group_carrier GD`)]);
      ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "rfix" (MP_TAC o SPECL
     [`t:C->C`; `ph:(B->num->int->bool)->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `f:B->num->int->bool` o CONJUNCT2) THEN
    REWRITE_TAC[RESTRICTION; hopf_point_action; o_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `~((x:real) < &1) /\ x <= &1 ==> x = &1`) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "fval" (fun th ->
    MP_TAC(MATCH_MP th
      (ASSUME `(ph0:(B->num->int->bool)->C) IN group_carrier GD`)) THEN
    MP_TAC(MATCH_MP th
      (ASSUME `(ph1:(B->num->int->bool)->C) IN group_carrier GD`))) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[ring_sub] THEN
  TRANS_TAC REAL_LE_TRANS
   `max ((g:C->real)((ph0:(B->num->int->bool)->C) f))
        (g(ring_neg c ((ph1:(B->num->int->bool)->C) f)))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value] o
      check (fun th ->
        concl th = `nonarchimedean_absolute_value c (g:C->real)`)) THEN
    ASM_SIMP_TAC[RING_NEG];
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                   `(ph1:(B->num->int->bool)->C) f`] ABSOLUTE_VALUE_NEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REAL_ARITH_TAC]);;

let PADIC_CARTIER_CLASS_IDEMPOTENT = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b l N chi ph0.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module (padic_integer_ring p)
                         (algebra_module (padic_integer_ring p,s) hs)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (hs(l y x)) y)) /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        N subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN N
               ==> hopf_point_action s t q IN N) /\
        (!t z. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               z IN ring_carrier c /\ ring_pow c z p = ring_1 c
               ==> t z = ring_pow c z (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN N
               ==> hopf_point_action s t q =
                   group_pow (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     q (chi t)) /\
        ph0 IN hopf_points (padic_integer_ring p,
                            cartier_ring (padic_integer_ring p,s) hs (d,e),c)
                ((\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a (e x))),
                 h o padic_integer_inclusion p)
        ==> ?v. (!y. y IN b
                     ==> v y IN ring_carrier c /\ g(v y) <= &1 /\
                         !t. t IN group_carrier
                                   (galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                             (!y. y IN ring_carrier c /\ g y <= &1
                                  ==> g(ring_sub c (t y) y) < &1)
                             ==> t(v y) = v y) /\
                (!ph. ph IN hopf_points (padic_integer_ring p,
                          cartier_ring (padic_integer_ring p,s) hs (d,e),c)
                         ((\a. RESTRICTION (ring_carrier s)
                                 (\x. ring_mul (padic_integer_ring p) a
                                        (e x))),
                          h o padic_integer_inclusion p)
                      ==> ring_sum c b (\y. ring_mul c (v y) (ph(l y))) =
                          if !n. n IN N
                                 ==> ring_sum c b
                                      (\y. ring_mul c (n y) (ph(l y))) =
                                     ring_sum c b
                                      (\y. ring_mul c (n y) (ph0(l y)))
                          then ring_1 c else ring_0 c)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `X = hopf_points (padic_integer_ring p,
                     cartier_ring (padic_integer_ring p,s)
                       (hs:(num->int->bool)->B) (d,e),c:C ring)
         ((\a. RESTRICTION (ring_carrier s)
                 (\x. ring_mul (padic_integer_ring p) a
                        ((e:B->num->int->bool) x))),
          u:(num->int->bool)->C)` THEN
  STRIP_TAC THEN
  MP_TAC(GEN `ph1:(B->num->int->bool)->C`
   (ISPECL [`p:num`; `c:C ring`;
            `h:((num->int->bool)#(num->int->bool)->bool)->C`;
            `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
            `d:B->(B#B->num->int->bool)->bool`;
            `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
            `l:B->B->num->int->bool`; `N:(B->C)->bool`;
            `chi:(C->C)->num`; `ph0:(B->num->int->bool)->C`;
            `ph1:(B->num->int->bool)->C`]
     PADIC_CARTIER_CLASSES_SEPARATED)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ff:((B->num->int->bool)->C)->B->num->int->bool` (LABEL_TAC "sep")) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c0:(B->num->int->bool)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `c0:(B->num->int->bool)->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`;
                 `c0:(B->num->int->bool)->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ccar") (LABEL_TAC "crest")) THEN
  REMOVE_THEN "crest" (K ALL_TAC) THEN
  ABBREV_TAC
   `G = {t:C->C | t IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (u:(num->int->bool)->C)) /\
                  (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                       ==> g(ring_sub c (t y) y) < &1)}` THEN
  SUBGOAL_THEN `!t. t IN G ==> ring_homomorphism(c,c) (t:C->C)`
  (LABEL_TAC "Ghom") THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `ob = {x:C | x IN ring_carrier c /\ (g:C->real) x <= &1 /\
                !t. t IN G ==> t x = x}` THEN
  SUBGOAL_THEN `(ob:C->bool) subring_of c` ASSUME_TAC THENL
   [EXPAND_TAC "ob" THEN MATCH_MP_TAC FIXED_UNIT_BALL_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ob:C->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> (u:(num->int->bool)->C) a IN ob`
  (LABEL_TAC "uob") THENL
   [X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:(num->int->bool)->C) a IN ring_carrier c` ASSUME_TAC
    THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    EXPAND_TAC "ob" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(u:(num->int->bool)->C) a IN ring_carrier c`)]) o
        check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "integral_element")) (concl th) &&
          can (find_term ((=) `g:C->real`)) (concl th))) THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM; IN_GALOIS_GROUP] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = {ph1:(B->num->int->bool)->C |
         ph1 IN X /\
         ~(!n. n IN N
               ==> ring_sum c b
                    (\y. ring_mul c ((n:B->C) y)
                          (ph1((l:B->B->num->int->bool) y))) =
                   ring_sum c b
                    (\y. ring_mul c (n y)
                          ((ph0:(B->num->int->bool)->C) (l y))))}` THEN
  SUBGOAL_THEN `FINITE(k:((B->num->int->bool)->C)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph1:(B->num->int->bool)->C.
       ph1 IN X /\
       ~(!n. n IN N
             ==> ring_sum c b
                  (\y. ring_mul c ((n:B->C) y)
                        (ph1((l:B->B->num->int->bool) y))) =
                 ring_sum c b
                  (\y. ring_mul c (n y)
                        ((ph0:(B->num->int->bool)->C) (l y)))) <=>
       ph1 IN k`
  (fun th -> REMOVE_THEN "sep" (LABEL_TAC "sep" o REWRITE_RULE[th])) THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!j:(B->num->int->bool)->C. j IN k ==> j IN X`
  (LABEL_TAC "kX") THENL
   [EXPAND_TAC "k" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph:(B->num->int->bool)->C.
       ph IN X
       ==> ring_homomorphism(cartier_ring (padic_integer_ring p,s)
                              (hs:(num->int->bool)->B) (d,e),c) ph`
  (LABEL_TAC "phhom") THENL
   [EXPAND_TAC "X" THEN SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) y.
       ph IN X /\ y IN b ==> ph((l:B->B->num->int->bool) y) IN ring_carrier c`
  (LABEL_TAC "phl") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `cartier_ring (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(j:(B->num->int->bool)->C) y.
       j IN k /\ y IN b
       ==> (ff:((B->num->int->bool)->C)->B->num->int->bool) j y IN
           ring_carrier(padic_integer_ring p)`
  (LABEL_TAC "Fy") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "sep" (MP_TAC o CONJUNCT1 o
      C MP (ASSUME `(j:(B->num->int->bool)->C) IN k`) o
      SPEC `j:(B->num->int->bool)->C`) THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module (padic_integer_ring p)
        (algebra_module (padic_integer_ring p,s) (hs:(num->int->bool)->B))`
    MP_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN b
          ==> (e:B->num->int->bool) y IN ring_carrier(padic_integer_ring p)`
  (LABEL_TAC "ey") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [hopf_algebra] o check (fun th ->
        concl th = `hopf_algebra (padic_integer_ring p,s)
                      (hs:(num->int->bool)->B) (d,e,i)`)) THEN
    SIMP_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) j.
       ph IN X /\ j IN k
       ==> ph((ff:((B->num->int->bool)->C)->B->num->int->bool) j) IN ob`
  (LABEL_TAC "phF") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "sep" (MP_TAC o
      C MP (ASSUME `(j:(B->num->int->bool)->C) IN k`) o
      SPEC `j:(B->num->int->bool)->C`) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))
        (ASSUME `(ph:(B->num->int->bool)->C) IN X`))) THEN
    STRIP_TAC THEN
    EXPAND_TAC "ob" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)` THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN ob ==> x IN ring_carrier c` (LABEL_TAC "obc") THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(j:(B->num->int->bool)->C) y.
       j IN k /\ y IN b
       ==> (u:(num->int->bool)->C)
            ((ff:((B->num->int->bool)->C)->B->num->int->bool) j y) IN ob`
  (LABEL_TAC "Fyo") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "uob" MATCH_MP_TAC THEN
    USE_THEN "Fy" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN b
          ==> (u:(num->int->bool)->C)((e:B->num->int->bool) y) IN ob`
  (LABEL_TAC "eyo") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "uob" MATCH_MP_TAC THEN
    USE_THEN "ey" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:(B->num->int->bool)->C.
       j IN k
       ==> ~(ring_sub c ((ph0:(B->num->int->bool)->C)
                          ((ff:((B->num->int->bool)->C)->B->num->int->bool)
                            j))
                        (j(ff j)) = ring_0 c) /\
           ring_inv c (ring_sub c (ph0(ff j)) (j(ff j))) IN ob`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `j:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub c ((ph0:(B->num->int->bool)->C)
                   ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                 (j(ff j)) IN ob`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN USE_THEN "phF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "kX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:C->real)(ring_sub c ((ph0:(B->num->int->bool)->C)
                   ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                 (j(ff j))) = &1`
    ASSUME_TAC THENL
     [USE_THEN "sep" (MP_TAC o
        C MP (ASSUME `(j:(B->num->int->bool)->C) IN k`) o
        SPEC `j:(B->num->int->bool)->C`) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `(g:C->real)(ring_sub c ((ph0:(B->num->int->bool)->C)
                   ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                 (j(ff j))) = &1` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
      REWRITE_TAC[absolute_value] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_0 c:C` o CONJUNCT1) THEN
      REWRITE_TAC[RING_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `G:(C->C)->bool`;
                   `ring_sub c ((ph0:(B->num->int->bool)->C)
                     ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                     (j(ff j))`] FIXED_UNIT_BALL_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `ob:C->bool`;
                   `ring_sub c ((ph0:(B->num->int->bool)->C)
                     ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                     (j(ff j))`] RING_UNIT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph:(B->num->int->bool)->C.
       ph IN X
       ==> ring_sum c b
            (\y. ring_mul c ((u:(num->int->bool)->C)((e:B->num->int->bool) y))
                  (ph((l:B->B->num->int->bool) y))) = ring_1 c`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                   `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`] CARTIER_RING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)] THEN
    SUBGOAL_THEN
     `(ph:(B->num->int->bool)->C)
        (RESTRICTION (ring_carrier s) (e:B->num->int->bool)) = ring_1 c`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) =
          `RESTRICTION (ring_carrier s) (e:B->num->int->bool)`)) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      USE_THEN "phhom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `RESTRICTION (ring_carrier s) (e:B->num->int->bool)`]
      CARTIER_POINTS_DUAL_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) =
          `RESTRICTION (ring_carrier s) (e:B->num->int->bool)`)) THEN
      USE_THEN "ccar" (SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s`
     (fun th -> REWRITE_TAC[RESTRICTION; th]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) j.
       ph IN X /\ j IN k
       ==> ph((ff:((B->num->int->bool)->C)->B->num->int->bool) j) =
           ring_sum c b
            (\y. ring_mul c ((u:(num->int->bool)->C)(ff j y))
                  (ph((l:B->B->num->int->bool) y)))`
  (LABEL_TAC "expand") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `(ff:((B->num->int->bool)->C)->B->num->int->bool) j`]
      CARTIER_POINTS_DUAL_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "sep" (MP_TAC o CONJUNCT1 o
        C MP (ASSUME `(j:(B->num->int->bool)->C) IN k`) o
        SPEC `j:(B->num->int->bool)->C`) THEN
      SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!U E P (al:C) a.
       al IN ring_carrier c /\ a IN ring_carrier c /\
       (!y:B. y IN b
              ==> U y IN ring_carrier c /\ E y IN ring_carrier c /\
                  P y IN ring_carrier c)
       ==> ring_sum c b
            (\y. ring_mul c (ring_mul c al (ring_sub c (U y)
                                              (ring_mul c a (E y))))
                  (P y)) =
           ring_mul c al
            (ring_sub c (ring_sum c b (\y. ring_mul c (U y) (P y)))
                        (ring_mul c a
                          (ring_sum c b (\y. ring_mul c (E y) (P y)))))`
  (LABEL_TAC "lin") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `\y:B. ring_mul c ((E:B->C) y) ((P:B->C) y)`;
                   `a:C`; `b:B->bool`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MP_TAC(ISPECL [`c:C ring`; `\y:B. ring_mul c ((U:B->C) y) ((P:B->C) y)`;
                   `\y:B. ring_mul c a (ring_mul c ((E:B->C) y) ((P:B->C) y))`;
                   `b:B->bool`] RING_SUM_SUB) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MP_TAC(ISPECL [`c:C ring`;
                   `\y:B. ring_sub c (ring_mul c ((U:B->C) y) ((P:B->C) y))
                            (ring_mul c a (ring_mul c ((E:B->C) y) (P y)))`;
                   `al:C`; `b:B->bool`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r al a u e p:A.
        al IN ring_carrier r /\ a IN ring_carrier r /\ u IN ring_carrier r /\
        e IN ring_carrier r /\ p IN ring_carrier r
        ==> ring_mul r (ring_mul r al (ring_sub r u (ring_mul r a e))) p =
            ring_mul r al (ring_sub r (ring_mul r u p)
                                      (ring_mul r a (ring_mul r e p)))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) j.
       ph IN X /\ j IN k
       ==> ring_sum c b
            (\y. ring_mul c
                  (ring_mul c
                    (ring_inv c (ring_sub c ((ph0:(B->num->int->bool)->C)
                      ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                      (j(ff j))))
                    (ring_sub c ((u:(num->int->bool)->C)(ff j y))
                       (ring_mul c (j(ff j)) (u((e:B->num->int->bool) y)))))
                  (ph((l:B->B->num->int->bool) y))) =
           ring_mul c (ring_inv c (ring_sub c (ph0(ff j)) (j(ff j))))
                      (ring_sub c (ph(ff j)) (j(ff j)))`
  (LABEL_TAC "fac") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(j:(B->num->int->bool)->C) IN X` ASSUME_TAC THENL
     [USE_THEN "kX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv c (ring_sub c ((ph0:(B->num->int->bool)->C)
        ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
        ((j:(B->num->int->bool)->C)(ff j))) IN ring_carrier c /\
      j(ff j) IN ring_carrier c /\
      (ph:(B->num->int->bool)->C)(ff j) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "obc" MATCH_MP_TAC THENL
       [USE_THEN "inv" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(j:(B->num->int->bool)->C) IN k`)]);
        USE_THEN "phF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "phF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "lin" (MP_TAC o BETA_RULE o SPECL
     [`\y:B. (u:(num->int->bool)->C)
               ((ff:((B->num->int->bool)->C)->B->num->int->bool)
                 (j:(B->num->int->bool)->C) y)`;
      `\y:B. (u:(num->int->bool)->C)((e:B->num->int->bool) y)`;
      `\y:B. (ph:(B->num->int->bool)->C)((l:B->B->num->int->bool) y)`;
      `ring_inv c (ring_sub c ((ph0:(B->num->int->bool)->C)
         ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
         ((j:(B->num->int->bool)->C)(ff j)))`;
      `(j:(B->num->int->bool)->C)
         ((ff:((B->num->int->bool)->C)->B->num->int->bool) j)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "obc" MATCH_MP_TAC THEN USE_THEN "Fyo" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "obc" MATCH_MP_TAC THEN USE_THEN "eyo" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "phl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "one" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(ph:(B->num->int->bool)->C) IN X`)]) THEN
    USE_THEN "expand" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(ph:(B->num->int->bool)->C) IN X`)
            (ASSUME `(j:(B->num->int->bool)->C) IN k`)))]) THEN
    REWRITE_TAC[MATCH_MP RING_MUL_RID (ASSUME
     `(j:(B->num->int->bool)->C)
        ((ff:((B->num->int->bool)->C)->B->num->int->bool) j) IN
      ring_carrier c`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`; `l:B->B->num->int->bool`;
                 `ob:C->bool`;
                 `\(j:(B->num->int->bool)->C) (y:B).
                    ring_mul c
                     (ring_inv c (ring_sub c ((ph0:(B->num->int->bool)->C)
                       ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                       (j(ff j))))
                     (ring_sub c ((u:(num->int->bool)->C)(ff j y))
                        (ring_mul c (j(ff j)) (u((e:B->num->int->bool) y))))`;
                 `k:((B->num->int->bool)->C)->bool`]
    CARTIER_PAIRING_PRODUCT_VECTORS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:(B->num->int->bool)->C`; `y:B`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(j:(B->num->int->bool)->C) IN X` ASSUME_TAC THENL
     [USE_THEN "kX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "inv" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:(B->num->int->bool)->C) IN k`)]);
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "Fyo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "phF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "eyo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `v:B->C`
      (CONJUNCTS_THEN2 (LABEL_TAC "vob") (LABEL_TAC "vprod")))] THEN
  EXISTS_TAC `v:B->C` THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "vob" (MP_TAC o C MP (ASSUME `(y:B) IN b`) o SPEC `y:B`) THEN
    EXPAND_TAC "ob" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
  USE_THEN "vprod" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(ph:(B->num->int->bool)->C) IN X`)]) THEN
  SUBGOAL_THEN
   `ring_product c k
     (\j. ring_sum c b
           (\y. ring_mul c
                 (ring_mul c
                   (ring_inv c (ring_sub c ((ph0:(B->num->int->bool)->C)
                     ((ff:((B->num->int->bool)->C)->B->num->int->bool) j))
                     (j(ff j))))
                   (ring_sub c ((u:(num->int->bool)->C)(ff j y))
                      (ring_mul c (j(ff j)) (u((e:B->num->int->bool) y)))))
                 ((ph:(B->num->int->bool)->C)
                   ((l:B->B->num->int->bool) y)))) =
    ring_product c k
     (\j. ring_mul c (ring_inv c (ring_sub c (ph0(ff j)) (j(ff j))))
                     (ring_sub c (ph(ff j)) (j(ff j))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN
    X_GEN_TAC `j:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "fac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
    X_GEN_TAC `j:(B->num->int->bool)->C` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(j:(B->num->int->bool)->C) IN X` ASSUME_TAC THENL
     [USE_THEN "kX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "sep" (MP_TAC o
      SPECL [`ph:(B->num->int->bool)->C`; `ph0:(B->num->int->bool)->C`] o
      CONJUNCT1 o CONJUNCT2 o
      C MP (ASSUME `(j:(B->num->int->bool)->C) IN k`) o
      SPEC `j:(B->num->int->bool)->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN
      USE_THEN "obc" MATCH_MP_TAC THEN USE_THEN "phF" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "inv" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:(B->num->int->bool)->C) IN k`)])];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:(B->num->int->bool)->C) IN k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `k:((B->num->int->bool)->C)->bool`;
                 `\j. ring_mul c (ring_inv c (ring_sub c
                        ((ph0:(B->num->int->bool)->C)
                          ((ff:((B->num->int->bool)->C)->B->num->int->bool)
                            j)) (j(ff j))))
                        (ring_sub c ((ph:(B->num->int->bool)->C)(ff j))
                                    (j(ff j)))`]
    INTEGRAL_DOMAIN_PRODUCT_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `ph:(B->num->int->bool)->C` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ph:(B->num->int->bool)->C)
      ((ff:((B->num->int->bool)->C)->B->num->int->bool) ph) IN
    ring_carrier c`
  ASSUME_TAC THENL
   [USE_THEN "obc" MATCH_MP_TAC THEN USE_THEN "phF" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_SUB_REFL (ASSUME
   `(ph:(B->num->int->bool)->C)
      ((ff:((B->num->int->bool)->C)->B->num->int->bool) ph) IN
    ring_carrier c`)] THEN
  MATCH_MP_TAC RING_MUL_RZERO THEN USE_THEN "obc" MATCH_MP_TAC THEN
  USE_THEN "inv" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(ph:(B->num->int->bool)->C) IN k`)]));;

(* ------------------------------------------------------------------------- *)
(* The Kummer units (K). Let E be the idempotent of the class of a Cartier   *)
(* point ph0 and G(q) = (q*E)(y) for a point q and a basis element y. For m  *)
(* in n, m*E = <m,ph0> E by HOPF_CONV_VECTOR_EIGEN, so with the              *)
(* associativity of the convolution an inertia element t multiplies G(q) by  *)
(* the p-th root of unity <(t q)/q, ph0>, since t q / q lies in n. As ph0    *)
(* sees q*E as <q,ph0>, a root of unity, some y has g(G(q)) = 1              *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT). The finite set U of these    *)
(* unit values over all points q and Cartier points ph0 then has             *)
(* inertia-fixed p-th powers, and an inertia element fixing U has <(t q)/q,  *)
(* ph0> = 1 for every ph0, so it fixes every point by                        *)
(* CARTIER_PAIRING_SEPARATES_POINTS                                          *)
(* (HOPF_POINTS_PADIC_INERTIA_KUMMER_UNITS).                                 *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_INERTIA_KUMMER_UNITS = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b N chi.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        N subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN N
               ==> hopf_point_action s t q IN N) /\
        (!t z. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               z IN ring_carrier c /\ ring_pow c z p = ring_1 c
               ==> t z = ring_pow c z (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN N
               ==> hopf_point_action s t q =
                   group_pow (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     q (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)
               ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     (hopf_point_action s t q) q IN N)
        ==> ?U. FINITE U /\
                (!z. z IN U
                     ==> z IN ring_carrier c /\ g z = &1 /\
                         !t. t IN group_carrier
                                   (galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                             (!y. y IN ring_carrier c /\ g y <= &1
                                  ==> g(ring_sub c (t y) y) < &1)
                             ==> t(ring_pow c z p) = ring_pow c z p) /\
                (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1) /\
                     (!z. z IN U ==> t z = z)
                     ==> !q. q IN hopf_points (padic_integer_ring p,s,c)
                                   (hs,h o padic_integer_inclusion p)
                             ==> hopf_point_action s t q = q)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `P = hopf_points (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
  ABBREV_TAC
   `GG = hopf_point_group (padic_integer_ring p,s,c)
           (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i)` THEN
  ABBREV_TAC
   `X = hopf_points (padic_integer_ring p,
                     cartier_ring (padic_integer_ring p,s)
                       (hs:(num->int->bool)->B) (d,e),c:C ring)
         ((\a. RESTRICTION (ring_carrier s)
                 (\x. ring_mul (padic_integer_ring p) a
                        ((e:B->num->int->bool) x))),
          u:(num->int->bool)->C)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    ALGEBRA_MODULE_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:B->B->num->int->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c0:(B->num->int->bool)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `c0:(B->num->int->bool)->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                               ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`;
                 `c0:(B->num->int->bool)->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD(b:B->bool) <= CARD(X:((B->num->int->bool)->C)->bool)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(GEN `ph0:(B->num->int->bool)->C`
   (ISPECL [`p:num`; `c:C ring`;
            `h:((num->int->bool)#(num->int->bool)->bool)->C`;
            `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
            `d:B->(B#B->num->int->bool)->bool`;
            `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
            `l:B->B->num->int->bool`; `N:(B->C)->bool`;
            `chi:(C->C)->num`; `ph0:(B->num->int->bool)->C`]
     PADIC_CARTIER_CLASS_IDEMPOTENT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `EE:((B->num->int->bool)->C)->B->C`
    (LABEL_TAC "Eprop")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!x y:real. &0 <= x /\ x <= &1 /\ &0 <= y /\ y <= &1
          ==> &0 <= x * y /\ x * y <= &1`
  (LABEL_TAC "le1") THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= &1 * &1 ==> a <= &1`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN ring_carrier c
          ==> &0 <= (g:C->real) x /\
              (g x <= &1 <=>
               integral_element (padic_integer_ring p,c)
                (u:(num->int->bool)->C) x)`
  (LABEL_TAC "gint") THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [absolute_value] o
      check (fun th -> concl th = `absolute_value c (g:C->real)`)) THEN
    DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "integral_element")) (concl th) &&
      can (find_term ((=) `g:C->real`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph:(B->num->int->bool)->C.
       ph IN X
       ==> algebra_homomorphism
            (padic_integer_ring p,
             cartier_ring (padic_integer_ring p,s)
               (hs:(num->int->bool)->B) (d,e),c)
            ((\a. RESTRICTION (ring_carrier s)
                    (\x. ring_mul (padic_integer_ring p) a
                           ((e:B->num->int->bool) x))),
             (u:(num->int->bool)->C)) ph`
  (LABEL_TAC "phalg") THENL
   [EXPAND_TAC "X" THEN SIMP_TAC[IN_HOPF_POINTS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) y.
       ph IN X /\ y IN b
       ==> ph((l:B->B->num->int->bool) y) IN ring_carrier c /\
           &0 <= (g:C->real)(ph(l y)) /\ g(ph(l y)) <= &1`
  (LABEL_TAC "phl") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                   `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`] CARTIER_RING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN
     `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
       ((ph:(B->num->int->bool)->C)((l:B->B->num->int->bool) y))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
      EXISTS_TAC `cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)` THEN
      EXISTS_TAC
       `\a. RESTRICTION (ring_carrier s)
              (\x. ring_mul (padic_integer_ring p) a
                     ((e:B->num->int->bool) x))` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ph:(B->num->int->bool)->C)((l:B->B->num->int->bool) y) IN
      ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gint" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `(ph:(B->num->int->bool)->C)((l:B->B->num->int->bool) y) IN
      ring_carrier c`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(q:B->C) y.
       q IN P /\ y IN b
       ==> q y IN ring_carrier c /\ &0 <= (g:C->real)(q y) /\ g(q y) <= &1`
  (LABEL_TAC "pq") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
       ((q:B->C) y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
      EXISTS_TAC `s:B ring` THEN EXISTS_TAC `hs:(num->int->bool)->B` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      UNDISCH_TAC `(q:B->C) IN P` THEN EXPAND_TAC "P" THEN
      SIMP_TAC[IN_HOPF_POINTS];
      ALL_TAC] THEN
    SUBGOAL_THEN `(q:B->C) y IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gint" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `(q:B->C) y IN ring_carrier c`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2 y:B.
       y1 IN b /\ y2 IN b /\ y IN b
       ==> hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
             (hs:(num->int->bool)->B,(\x. x)) d
             ((l:B->B->num->int->bool) y1) (l y2) y IN
           ring_carrier(padic_integer_ring p)`
  (LABEL_TAC "scr") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra] o
      check (fun th -> concl th =
        `hopf_algebra (padic_integer_ring p,s) (hs:(num->int->bool)->B)
                      (d,e,i)`)) THEN
    SUBGOAL_THEN
     `hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
        (hs:(num->int->bool)->B,(\x. x)) d
        ((l:B->B->num->int->bool) y1) (l y2) IN
      group_carrier(FST(dual_module (padic_integer_ring p)
                         (algebra_module (padic_integer_ring p,s) hs)))`
    MP_TAC THENL
     [MATCH_MP_TAC HOPF_CONV_DUAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module (padic_integer_ring p)
        (algebra_module (padic_integer_ring p,s) (hs:(num->int->bool)->B))`
    MP_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2 y:B.
       y1 IN b /\ y2 IN b /\ y IN b
       ==> (u:(num->int->bool)->C)
            (hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
              (hs:(num->int->bool)->B,(\x. x)) d
              ((l:B->B->num->int->bool) y1) (l y2) y) IN ring_carrier c /\
           &0 <= (g:C->real)(u(hopf_conv (padic_integer_ring p,s,
                                           padic_integer_ring p)
                                (hs,(\x. x)) d (l y1) (l y2) y)) /\
           g(u(hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
                 (hs,(\x. x)) d (l y1) (l y2) y)) <= &1`
  (LABEL_TAC "sc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
        (hs:(num->int->bool)->B,(\x. x)) d
        ((l:B->B->num->int->bool) y1) (l y2) y IN
      ring_carrier(padic_integer_ring p)`
    ASSUME_TAC THENL
     [USE_THEN "scr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:(num->int->bool)->C)
       (hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
         (hs:(num->int->bool)->B,(\x. x)) d
         ((l:B->B->num->int->bool) y1) (l y2) y) IN ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gint" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `(u:(num->int->bool)->C)
       (hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
         (hs:(num->int->bool)->B,(\x. x)) d
         ((l:B->B->num->int->bool) y1) (l y2) y) IN ring_carrier c`)]) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "gmul" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [absolute_value] o
    check (fun th -> concl th = `absolute_value c (g:C->real)`)) THEN
  SUBGOAL_THEN
   `!(ph0:(B->num->int->bool)->C) y.
       ph0 IN X /\ y IN b
       ==> (EE:((B->num->int->bool)->C)->B->C) ph0 y IN ring_carrier c /\
           &0 <= (g:C->real)(EE ph0 y) /\ g(EE ph0 y) <= &1 /\
           !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (u:(num->int->bool)->C)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1)
               ==> t(EE ph0 y) = EE ph0 y`
  (LABEL_TAC "Eob") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "Eprop" (MP_TAC o SPEC `y:B` o CONJUNCT1 o
      C MP (ASSUME `(ph0:(B->num->int->bool)->C) IN X`) o
      SPEC `ph0:(B->num->int->bool)->C`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gint" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `(EE:((B->num->int->bool)->C)->B->C) ph0 y IN ring_carrier c`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph0 ph:(B->num->int->bool)->C.
       ph0 IN X /\ ph IN X
       ==> ring_sum c b
            (\y. ring_mul c ((EE:((B->num->int->bool)->C)->B->C) ph0 y)
                  (ph((l:B->B->num->int->bool) y))) =
           if !n. n IN N
                  ==> ring_sum c b (\y. ring_mul c ((n:B->C) y) (ph(l y))) =
                      ring_sum c b (\y. ring_mul c (n y) (ph0(l y)))
           then ring_1 c else ring_0 c`
  (LABEL_TAC "Eval") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "Eprop" (MP_TAC o SPEC `ph:(B->num->int->bool)->C` o
      CONJUNCT2 o
      C MP (ASSUME `(ph0:(B->num->int->bool)->C) IN X`) o
      SPEC `ph0:(B->num->int->bool)->C`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cv = \(q:B->C) (v:B->C) (y:B).
           ring_sum c b
            (\y1. ring_sum c b
              (\y2. ring_mul c
                     ((u:(num->int->bool)->C)
                       (hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
                          (hs:(num->int->bool)->B,(\x. x)) d
                          ((l:B->B->num->int->bool) y1) (l y2) y))
                     (ring_mul c (q y1) (v y2))))` THEN
  SUBGOAL_THEN
   `!(q:B->C) (v:B->C) y.
       q IN P /\
       (!y. y IN b
            ==> v y IN ring_carrier c /\ &0 <= (g:C->real)(v y) /\
                g(v y) <= &1) /\
       y IN b
       ==> cv q v y IN ring_carrier c /\ &0 <= g(cv q v y) /\
           g(cv q v y) <= &1`
  (LABEL_TAC "cvc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "cv" THEN
    REWRITE_TAC[RING_SUM] THEN
    USE_THEN "gint" (fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th (ISPECL
     [`c:C ring`; `b:B->bool`;
      `\y1:B. ring_sum c b
              (\y2:B. ring_mul c
                     ((u:(num->int->bool)->C)
                       (hopf_conv (padic_integer_ring p,s,padic_integer_ring p)
                          (hs:(num->int->bool)->B,(\x. x)) d
                          ((l:B->B->num->int->bool) y1) (l y2) y))
                     (ring_mul c ((q:B->C) y1) ((v:B->C) y2)))`] RING_SUM))])
    THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
    ASM_REWRITE_TAC[REAL_POS; RING_SUM] THEN
    X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
    ASM_REWRITE_TAC[REAL_POS] THEN
    X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
    USE_THEN "sc" (MP_TAC o SPECL [`y1:B`; `y2:B`; `y:B`]) THEN
    USE_THEN "pq" (MP_TAC o SPECL [`q:B->C`; `y1:B`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y2:B` o check (fun th ->
      is_forall(concl th) && free_in `v:B->C` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "gmul" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    USE_THEN "le1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "le1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Gcar") (CONJUNCTS_THEN2
   (LABEL_TAC "Gid") (CONJUNCTS_THEN2 (LABEL_TAC "Ginv") (LABEL_TAC "Gmul"))))
  THEN
  SUBGOAL_THEN `(N:(B->C)->bool) SUBSET P` ASSUME_TAC THENL
   [USE_THEN "Gcar" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(q:B->C) (ph:(B->num->int->bool)->C).
       q IN P /\ ph IN X
       ==> ring_pow c (ring_sum c b
             (\y. ring_mul c (q y) (ph((l:B->B->num->int->bool) y)))) p =
           ring_1 c`
  (LABEL_TAC "pair") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q:B->C`; `p:num`] CARTIER_PAIRING_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(q:B->C) IN P`)]) o check (fun th ->
        is_forall(concl th) && free_in `P:(B->C)->bool` (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_pow")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q:B->C`] CARTIER_PAIRING_UNITS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(q:B->C) (ph:(B->num->int->bool)->C) v.
       q IN P /\ ph IN X /\ (!y. y IN b ==> v y IN ring_carrier c)
       ==> ring_sum c b
            (\y. ring_mul c (cv q v y) (ph((l:B->B->num->int->bool) y))) =
           ring_mul c (ring_sum c b (\y. ring_mul c (q y) (ph(l y))))
                      (ring_sum c b (\y. ring_mul c (v y) (ph(l y))))`
  (LABEL_TAC "Lconv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "cv" THEN
    MATCH_MP_TAC CARTIER_PAIRING_CONV_VECTORS THEN
    MAP_EVERY EXISTS_TAC [`e:B->num->int->bool`; `i:B->B`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "pq" (MP_TAC o SPECL [`q:B->C`; `y:B`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph0:(B->num->int->bool)->C) (q:B->C) (m:B->C).
       ph0 IN X /\ q IN P /\ m IN N
       ==> !y. y IN b
               ==> cv m (cv q ((EE:((B->num->int->bool)->C)->B->C) ph0)) y =
                   ring_mul c
                    (ring_sum c b
                      (\y. ring_mul c (m y)
                            (ph0((l:B->B->num->int->bool) y))))
                    (cv q (EE ph0) y)`
  (LABEL_TAC "eig") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(m:B->C) IN P` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:B. y IN b
            ==> (EE:((B->num->int->bool)->C)->B->C) ph0 y IN ring_carrier c /\
                &0 <= (g:C->real)(EE ph0 y) /\ g(EE ph0 y) <= &1`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "Eob" (MP_TAC o SPECL
       [`ph0:(B->num->int->bool)->C`; `y:B`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `m:B->C`;
                   `cv (q:B->C) ((EE:((B->num->int->bool)->C)->B->C) ph0):
                    B->C`;
                   `ring_sum c b
                     (\y. ring_mul c ((m:B->C) y)
                           ((ph0:(B->num->int->bool)->C)
                             ((l:B->B->num->int->bool) y)))`]
      HOPF_CONV_VECTOR_EIGEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM; LE_REFL] THEN CONJ_TAC THENL
       [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        USE_THEN "cvc" (MP_TAC o SPECL
         [`q:B->C`; `(EE:((B->num->int->bool)->C)->B->C) ph0`; `y:B`]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
      USE_THEN "Lconv" (MP_TAC o SPECL
       [`q:B->C`; `ph:(B->num->int->bool)->C`;
        `(EE:((B->num->int->bool)->C)->B->C) ph0`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "Eval" (MP_TAC o SPECL
       [`ph0:(B->num->int->bool)->C`; `ph:(B->num->int->bool)->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THENL
       [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(m:B->C) IN N`)]) o check (fun th ->
            is_forall(concl th) && free_in `N:(B->C)->bool` (concl th) &&
            free_in `ph:(B->num->int->bool)->C` (concl th)));
        SIMP_TAC[RING_MUL_RZERO; RING_SUM]];
      EXPAND_TAC "cv" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:C->C) (q:B->C) (v:B->C) y.
       ring_homomorphism(c,c) t /\
       (!a. a IN ring_carrier(padic_integer_ring p)
            ==> t((u:(num->int->bool)->C) a) = u a) /\
       (!y. y IN b
            ==> q y IN ring_carrier c /\ v y IN ring_carrier c /\
                t(v y) = v y) /\
       y IN b
       ==> t(cv q v y) = cv (\y. t(q y)) v y`
  (LABEL_TAC "tconv") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tu")
      (CONJUNCTS_THEN2 (LABEL_TAC "tqv") ASSUME_TAC))) THEN
    EXPAND_TAC "cv" THEN
    W(fun (asl,w) ->
      MP_TAC(ISPECL [rand(rand(lhs w)); `b:B->bool`]
        (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(c,c) (t:C->C)`)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `y1:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      MP_TAC(ISPECL [rand(rand(lhs w)); `b:B->bool`]
        (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(c,c) (t:C->C)`)))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [USE_THEN "sc" (MP_TAC o SPECL [`y1:B`; `y2:B`; `y:B`]) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `y2:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "scr" (fun scr -> USE_THEN "sc" (fun sc ->
      USE_THEN "tu" (fun tu -> USE_THEN "tqv" (fun tqv ->
        let yy = CONJ (ASSUME `(y1:B) IN b`)
                   (CONJ (ASSUME `(y2:B) IN b`) (ASSUME `(y:B) IN b`)) in
        SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                   (ASSUME `ring_homomorphism(c,c) (t:C->C)`);
                 RING_MUL; CONJUNCT1(MATCH_MP sc yy);
                 MATCH_MP tu (MATCH_MP scr yy);
                 MATCH_MP tqv (ASSUME `(y1:B) IN b`);
                 MATCH_MP tqv (ASSUME `(y2:B) IN b`)]))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:C->C) (ph0:(B->num->int->bool)->C) (q:B->C).
       t IN group_carrier(galois_group(padic_integer_ring p,c)
                           (u:(num->int->bool)->C)) /\
       (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
            ==> g(ring_sub c (t y) y) < &1) /\
       ph0 IN X /\ q IN P
       ==> !y. y IN b
               ==> t(cv q ((EE:((B->num->int->bool)->C)->B->C) ph0) y) =
                   ring_mul c
                    (ring_sum c b
                      (\y. ring_mul c
                            (group_div GG (hopf_point_action s t q) q y)
                            (ph0((l:B->B->num->int->bool) y))))
                    (cv q (EE ph0) y)`
  (LABEL_TAC "tz") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `hopf_point_action s (t:C->C) (q:B->C) IN P` ASSUME_TAC
    THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `P:(B->C)->bool` &&
        can (find_term (fun x -> is_const x &&
          fst(dest_const x) = "hopf_points")) (lhs(concl th)))) THEN
      MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `m' = group_div GG (hopf_point_action s (t:C->C) q) (q:B->C)`
    THEN
    SUBGOAL_THEN `(m':B->C) IN N` ASSUME_TAC THENL
     [EXPAND_TAC "m'" THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `N:(B->C)->bool` (concl th) &&
        can (find_term (fun x -> is_const x &&
          fst(dest_const x) = "group_div")) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hopf_point_action s (t:C->C) (q:B->C) =
      hopf_conv (padic_integer_ring p,s,c) (hs:(num->int->bool)->B,u) d m' q`
    ASSUME_TAC THENL
     [USE_THEN "Gmul" (SUBST1_TAC o SYM) THEN EXPAND_TAC "m'" THEN
      USE_THEN "Gcar" (fun gc -> SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC;
        GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID; gc;
        ASSUME `(q:B->C) IN P`;
        ASSUME `hopf_point_action s (t:C->C) (q:B->C) IN P`]);
      ALL_TAC] THEN
    USE_THEN "tconv" (MP_TAC o SPECL
     [`t:C->C`; `q:B->C`; `(EE:((B->num->int->bool)->C)->B->C) ph0`;
      `y:B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(t:C->C) IN group_carrier(galois_group
           (padic_integer_ring p,c) (u:(num->int->bool)->C))` THEN
        SIMP_TAC[IN_GALOIS_GROUP];
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        USE_THEN "pq" (MP_TAC o SPECL [`q:B->C`; `z:B`]) THEN
        USE_THEN "Eob" (MP_TAC o SPECL
         [`ph0:(B->num->int->bool)->C`; `z:B`]) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(cv:(B->C)->(B->C)->B->C) (hopf_point_action s (t:C->C) (q:B->C))
         ((EE:((B->num->int->bool)->C)->B->C) ph0) y` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "cv" THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `y1:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
      REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
      SUBGOAL_THEN `(y1:B) IN ring_carrier s` (fun th -> REWRITE_TAC[th]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o
      check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `hopf_point_action s (t:C->C) (q:B->C)`)) THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `m':B->C`; `q:B->C`;
                   `(EE:((B->num->int->bool)->C)->B->C) ph0`]
      HOPF_CONV_VECTOR_ASSOC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "Eob" (MP_TAC o SPECL
       [`ph0:(B->num->int->bool)->C`; `z:B`]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `y:B`)] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "cv" THEN REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `y:B` o
      C MP (CONJ (ASSUME `(ph0:(B->num->int->bool)->C) IN X`)
             (CONJ (ASSUME `(q:B->C) IN P`) (ASSUME `(m':B->C) IN N`))) o
      SPECL [`ph0:(B->num->int->bool)->C`; `q:B->C`; `m':B->C`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "cv" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph0:(B->num->int->bool)->C) (q:B->C).
       ph0 IN X /\ q IN P
       ==> ?y:B. y IN b /\
                 (g:C->real)((cv:(B->C)->(B->C)->B->C) q
                   ((EE:((B->num->int->bool)->C)->B->C) ph0) y) = &1`
  (LABEL_TAC "unit") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:B. y IN b
            ==> (EE:((B->num->int->bool)->C)->B->C) ph0 y IN ring_carrier c /\
                &0 <= (g:C->real)(EE ph0 y) /\ g(EE ph0 y) <= &1`
    (LABEL_TAC "Ey") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "Eob" (MP_TAC o SPECL
       [`ph0:(B->num->int->bool)->C`; `y:B`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:B. y IN b
            ==> cv (q:B->C) ((EE:((B->num->int->bool)->C)->B->C) ph0) y IN
                ring_carrier c /\
                &0 <= (g:C->real)(cv q (EE ph0) y) /\ g(cv q (EE ph0) y) <= &1`
    (LABEL_TAC "cvy") THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "cvc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:C->real)(ring_sum c b
        (\y. ring_mul c
              (cv (q:B->C) ((EE:((B->num->int->bool)->C)->B->C) ph0) y)
              (ph0((l:B->B->num->int->bool) y)))) = &1`
    MP_TAC THENL
     [USE_THEN "Lconv" (MP_TAC o SPECL
       [`q:B->C`; `ph0:(B->num->int->bool)->C`;
        `(EE:((B->num->int->bool)->C)->B->C) ph0`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "Eval" (MP_TAC o
        C MP (CONJ (ASSUME `(ph0:(B->num->int->bool)->C) IN X`)
                   (ASSUME `(ph0:(B->num->int->bool)->C) IN X`)) o
        SPECL [`ph0:(B->num->int->bool)->C`; `ph0:(B->num->int->bool)->C`])
      THEN REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[RING_MUL_RID; RING_SUM] THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_ROOT_OF_UNITY THEN
      EXISTS_TAC `c:C ring` THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
      USE_THEN "pair" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
    DISCH_THEN(LABEL_TAC "ne1") THEN MATCH_MP_TAC REAL_LT_IMP_NE THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "cvy" (STRIP_ASSUME_TAC o C MP (ASSUME `(y:B) IN b`) o
      SPEC `y:B`) THEN
    USE_THEN "phl" (STRIP_ASSUME_TAC o
      C MP (CONJ (ASSUME `(ph0:(B->num->int->bool)->C) IN X`)
                 (ASSUME `(y:B) IN b`)) o
      SPECL [`ph0:(B->num->int->bool)->C`; `y:B`]) THEN
    USE_THEN "ne1" (ASSUME_TAC o C MP (ASSUME `(y:B) IN b`) o
      SPEC `y:B`) THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "gmul" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(cv:(B->C)->(B->C)->B->C) q
                ((EE:((B->num->int->bool)->C)->B->C) ph0) (y:B) IN
              ring_carrier c`)
     (ASSUME `(ph0:(B->num->int->bool)->C)((l:B->B->num->int->bool) y) IN
              ring_carrier c`))]) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(g:C->real)((cv:(B->C)->(B->C)->B->C) q
                 ((EE:((B->num->int->bool)->C)->B->C) ph0) (y:B)) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_ARITH `(x:real) <= &1 /\ ~(x = &1) ==> x < &1`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:C->C) (q:B->C).
       t IN group_carrier(galois_group(padic_integer_ring p,c)
                           (u:(num->int->bool)->C)) /\
       (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
            ==> g(ring_sub c (t y) y) < &1) /\
       q IN P
       ==> group_div GG (hopf_point_action s t q) q IN N /\
           group_div GG (hopf_point_action s t q) q IN P /\
           hopf_point_action s t q IN P`
  (LABEL_TAC "mN") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `N:(B->C)->bool` (concl th) &&
        can (find_term (fun x -> is_const x &&
          fst(dest_const x) = "group_div")) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `P:(B->C)->bool` &&
        can (find_term (fun x -> is_const x &&
          fst(dest_const x) = "hopf_points")) (lhs(concl th)))) THEN
      MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `{z:C | ?q ph0 y. q IN P /\ ph0 IN X /\ y IN b /\ (g:C->real) z = &1 /\
                    z = (cv:(B->C)->(B->C)->B->C) q
                          ((EE:((B->num->int->bool)->C)->B->C) ph0) y}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\x:(B->C)#((B->num->int->bool)->C)#B.
               (cv:(B->C)->(B->C)->B->C) (FST x)
                 ((EE:((B->num->int->bool)->C)->B->C) (FST(SND x)))
                 (SND(SND x)))
            ((P:(B->C)->bool) CROSS
             ((X:((B->num->int->bool)->C)->bool) CROSS (b:B->bool)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_CROSS THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_CROSS THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                  FST; SND] THEN
      MESON_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:C` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->C` (X_CHOOSE_THEN
      `ph0:(B->num->int->bool)->C` (X_CHOOSE_THEN `y:B`
      STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `z:C`)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(cv:(B->C)->(B->C)->B->C) q
        ((EE:((B->num->int->bool)->C)->B->C) ph0) y IN ring_carrier c`
    ASSUME_TAC THENL
     [USE_THEN "cvc" (MP_TAC o SPECL
       [`q:B->C`; `(EE:((B->num->int->bool)->C)->B->C) ph0`; `y:B`]) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "Eob" (MP_TAC o SPECL
       [`ph0:(B->num->int->bool)->C`; `z:B`]) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    USE_THEN "mN" (STRIP_ASSUME_TAC o
      C MP (CONJ (ASSUME `(t:C->C) IN group_carrier(galois_group
                   (padic_integer_ring p,c) (u:(num->int->bool)->C))`)
           (CONJ (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                          ==> g(ring_sub c ((t:C->C) y) y) < &1`)
                 (ASSUME `(q:B->C) IN P`))) o
      SPECL [`t:C->C`; `q:B->C`]) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_POW th)
      (ASSUME `(cv:(B->C)->(B->C)->B->C) q
        ((EE:((B->num->int->bool)->C)->B->C) ph0) y IN ring_carrier c`)]) o
      check (fun th -> concl th = `ring_homomorphism(c,c) (t:C->C)`)) THEN
    USE_THEN "tz" (MP_TAC o SPEC `y:B` o
      C MP (CONJ (ASSUME `(t:C->C) IN group_carrier(galois_group
                   (padic_integer_ring p,c) (u:(num->int->bool)->C))`)
           (CONJ (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                          ==> g(ring_sub c ((t:C->C) y) y) < &1`)
           (CONJ (ASSUME `(ph0:(B->num->int->bool)->C) IN X`)
                 (ASSUME `(q:B->C) IN P`)))) o
      SPECL [`t:C->C`; `ph0:(B->num->int->bool)->C`; `q:B->C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`c:C ring`; lhand(lhand(lhand w));
       rand(lhand(lhand w)); `p:num`] RING_MUL_POW)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pair" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `group_div GG (hopf_point_action s (t:C->C) q) (q:B->C) IN P`)
     (ASSUME `(ph0:(B->num->int->bool)->C) IN X`))]) THEN
    MATCH_MP_TAC RING_MUL_LID THEN MATCH_MP_TAC RING_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "tU"))) THEN
  X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  USE_THEN "mN" (STRIP_ASSUME_TAC o
    C MP (CONJ (ASSUME `(t:C->C) IN group_carrier(galois_group
                 (padic_integer_ring p,c) (u:(num->int->bool)->C))`)
         (CONJ (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                        ==> g(ring_sub c ((t:C->C) y) y) < &1`)
               (ASSUME `(q:B->C) IN P`))) o
    SPECL [`t:C->C`; `q:B->C`]) THEN
  SUBGOAL_THEN
   `!ph:(B->num->int->bool)->C.
       ph IN X
       ==> ring_sum c b
            (\y. ring_mul c
                  (group_div GG (hopf_point_action s (t:C->C) q) (q:B->C) y)
                  (ph((l:B->B->num->int->bool) y))) = ring_1 c`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "unit" (MP_TAC o
      C MP (CONJ (ASSUME `(ph:(B->num->int->bool)->C) IN X`)
                 (ASSUME `(q:B->C) IN P`)) o
      SPECL [`ph:(B->num->int->bool)->C`; `q:B->C`]) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(cv:(B->C)->(B->C)->B->C) q
        ((EE:((B->num->int->bool)->C)->B->C) ph) y IN ring_carrier c`
    ASSUME_TAC THENL
     [USE_THEN "cvc" (MP_TAC o SPECL
       [`q:B->C`; `(EE:((B->num->int->bool)->C)->B->C) ph`; `y:B`]) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "Eob" (MP_TAC o SPECL
       [`ph:(B->num->int->bool)->C`; `z:B`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((cv:(B->C)->(B->C)->B->C) q
         ((EE:((B->num->int->bool)->C)->B->C) ph) y = ring_0 c)`
    ASSUME_TAC THENL
     [DISCH_THEN(fun th -> UNDISCH_TAC
       `(g:C->real)((cv:(B->C)->(B->C)->B->C) q
          ((EE:((B->num->int->bool)->C)->B->C) ph) y) = &1` THEN
       REWRITE_TAC[th]) THEN
      FIRST_ASSUM(MP_TAC o SPEC `ring_0 c:C` o CONJUNCT1 o
        GEN_REWRITE_RULE I [absolute_value] o check (fun th ->
          concl th = `absolute_value c (g:C->real)`)) THEN
      REWRITE_TAC[RING_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    EXISTS_TAC `c:C ring` THEN
    EXISTS_TAC
     `(cv:(B->C)->(B->C)->B->C) q
        ((EE:((B->num->int->bool)->C)->B->C) ph) y` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_SUM];
      REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_MUL_LID (ASSUME
     `(cv:(B->C)->(B->C)->B->C) q
        ((EE:((B->num->int->bool)->C)->B->C) ph) y IN ring_carrier c`)] THEN
    USE_THEN "tz" (MP_TAC o SPEC `y:B` o
      C MP (CONJ (ASSUME `(t:C->C) IN group_carrier(galois_group
                   (padic_integer_ring p,c) (u:(num->int->bool)->C))`)
           (CONJ (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                          ==> g(ring_sub c ((t:C->C) y) y) < &1`)
           (CONJ (ASSUME `(ph:(B->num->int->bool)->C) IN X`)
                 (ASSUME `(q:B->C) IN P`)))) o
      SPECL [`t:C->C`; `ph:(B->num->int->bool)->C`; `q:B->C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "tU" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`q:B->C`; `ph:(B->num->int->bool)->C`; `y:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div GG (hopf_point_action s (t:C->C) q) (q:B->C) = group_id GG`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`;
                   `group_div GG (hopf_point_action s (t:C->C) q) (q:B->C)`;
                   `group_id GG:B->C`] CARTIER_PAIRING_SEPARATES_POINTS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [USE_THEN "Gid" (SUBST1_TAC o SYM) THEN
      USE_THEN "Gcar" (SUBST1_TAC o SYM) THEN REWRITE_TAC[GROUP_ID];
      ALL_TAC] THEN
    X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "one" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(ph:(B->num->int->bool)->C) IN X`)]) THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q:B->C`] CARTIER_PAIRING_UNITS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul GG (group_div GG (hopf_point_action s (t:C->C) q) (q:B->C))
                 q` THEN
  CONJ_TAC THENL
   [USE_THEN "Gcar" (fun gc -> SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC;
      GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID; gc;
      ASSUME `(q:B->C) IN P`;
      ASSUME `hopf_point_action s (t:C->C) (q:B->C) IN P`]);
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `group_id GG:B->C`)) THEN
    USE_THEN "Gcar" (fun gc -> SIMP_TAC[GROUP_MUL_LID; gc;
      ASSUME `(q:B->C) IN P`])]);;

(* ------------------------------------------------------------------------- *)
(* The assembly. For a crossed homomorphism z of V = k^2 with the lift E_z   *)
(* flat, flatordinary.ml's FLAT_EXTENSION_PADIC_ORDINARY_SHEAR gives a       *)
(* linear X with z + dX ordinary. E_{z+dX} is again flat: the shear (x,y)    *)
(* |-> (x, y - X x) is an equivariant isomorphism from E_z                   *)
(* (FLAT_EXTENSION_COBOUNDARY, with the pointwise identities                 *)
(* FREE_MODULE_DIV_MUL_REARRANGE of Library/modules.ml). For an ordinary z   *)
(* with E_z flat, take N the points of a model whose image lies in ku x ku,  *)
(* ku the line of u: N is Galois-stable, the inertia acts on it by the       *)
(* cyclotomic exponent and trivially modulo it, so by                        *)
(* HOPF_POINTS_PADIC_INERTIA_KUMMER_UNITS every t in J (the inertia elements *)
(* fixing mu_p and every unit whose p-th power is inertia-fixed) fixes every *)
(* point: act t = id and z t = 0 (FLAT_EXTENSION_PADIC_UNIT_ROOT_TRIVIAL).   *)
(* With FLAT_EXTENSION_PADIC_ORDINARY_SHEAR this gives                       *)
(* FLAT_EXTENSION_PADIC_ORDINARY_UNIT: z + dX is ordinary, and for t in J,   *)
(* act t = id and (z + dX) t = 0, which are ordinaryunit.ml's hunit and O3.  *)
(* ------------------------------------------------------------------------- *)

let FLAT_EXTENSION_COBOUNDARY = prove
 (`!(r:R ring) (w:W ring) (u:R->W) (k:K ring) (s:I->bool) act z X.
        ring_homomorphism(r,w) u /\
        group_action (galois_group(r,w) u)
          (group_carrier(FST(free_module k s))) act /\
        (!t. t IN group_carrier(galois_group(r,w) u)
             ==> module_homomorphism k (free_module k s,free_module k s)
                   (act t) /\
                 module_homomorphism k (free_module k s,free_module k s)
                   (z t)) /\
        module_homomorphism k (free_module k s,free_module k s) X /\
        flat_galois_module (r,w) u
         (prod_group (FST(free_module k s)) (FST(free_module k s)))
         (\t (x,y). act t x,
                    group_mul (FST(free_module k s)) (act t y)
                      (z t (act t x)))
        ==> flat_galois_module (r,w) u
             (prod_group (FST(free_module k s)) (FST(free_module k s)))
             (\t (x,y). act t x,
                        group_mul (FST(free_module k s)) (act t y)
                         (group_mul (FST(free_module k s)) (z t (act t x))
                           (group_div (FST(free_module k s))
                             (act t (X (act (group_inv (galois_group(r,w) u)
                                               t) (act t x))))
                             (X (act t x)))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `V = free_module (k:K ring) (s:I->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module (k:K ring) (V:(I->K) group#(K->(I->K)->I->K))`
  ASSUME_TAC THENL [EXPAND_TAC "V" THEN REWRITE_TAC[MODULE_FREE_MODULE];
                    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(FST(V:(I->K) group#(K->(I->K)->I->K)))`
  ASSUME_TAC THENL
   [MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL
      [`k:K ring`; `FST(V:(I->K) group#(K->(I->K)->I->K))`;
       `SND(V:(I->K) group#(K->(I->K)->I->K))`] MODULE_IMP_ABELIAN_GROUP))
      (ASSUME `module (k:K ring) (V:(I->K) group#(K->(I->K)->I->K))`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL
    [`k:K ring`; `FST(V:(I->K) group#(K->(I->K)->I->K))`;
     `SND(V:(I->K) group#(K->(I->K)->I->K))`; `X:(I->K)->I->K`]
    MODULE_HOMOMORPHISM_ENDO_CLAUSES)) th)) o check (fun th ->
      concl th = `module_homomorphism k
        (V:(I->K) group#(K->(I->K)->I->K),V) (X:(I->K)->I->K)`)) THEN
  DISCH_THEN(LABEL_TAC "Xl") THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(r,w) (u:R->W))
        ==> (!x. x IN group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K)))
                 ==> (act:(W->W)->(I->K)->I->K) t x IN group_carrier(FST V)) /\
            (!x y. x IN group_carrier(FST V) /\ y IN group_carrier(FST V)
                   ==> act t (group_div (FST V) x y) =
                       group_div (FST V) (act t x) (act t y)) /\
            (!x. x IN group_carrier(FST V)
                 ==> (z:(W->W)->(I->K)->I->K) t x IN group_carrier(FST V))`
  (LABEL_TAC "al") THENL
   [X_GEN_TAC `t:W->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME
      `(t:W->W) IN group_carrier(galois_group(r,w) (u:R->W))`) o
      SPEC `t:W->W` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun x -> is_const x &&
          fst(dest_const x) = "module_homomorphism")) (concl th))) THEN
    DISCH_THEN(CONJUNCTS_THEN (fun th ->
      MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`; `FST(V:(I->K) group#(K->(I->K)->I->K))`;
        `SND(V:(I->K) group#(K->(I->K)->I->K))`;
        rand(concl th)] MODULE_HOMOMORPHISM_ENDO_CLAUSES)) th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let mm' = rand w and MMP = rand(rator w) in
    MP_TAC(ISPECL [`r:R ring`; `w:W ring`; `u:R->W`;
      `prod_group (FST(V:(I->K) group#(K->(I->K)->I->K))) (FST V)`;
      `\t (x,y). (act:(W->W)->(I->K)->I->K) t x,
                 group_mul (FST(V:(I->K) group#(K->(I->K)->I->K)))
                   (act t y) ((z:(W->W)->(I->K)->I->K) t (act t x))`;
      MMP; mm';
      `\(x,y). (x:I->K),
               group_div (FST(V:(I->K) group#(K->(I->K)->I->K)))
                 (y:I->K) ((X:(I->K)->I->K) x)`]
     FLAT_GALOIS_MODULE_ISOMORPHIC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!a b:I->K.
       a IN group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K))) /\
       b IN group_carrier(FST V)
       ==> group_div (FST V) (group_mul (FST V) a b) b = a /\
           group_mul (FST V) (group_div (FST V) a b) b = a /\
           group_mul (FST V) a b IN group_carrier(FST V) /\
           group_div (FST V) a b IN group_carrier(FST V)`
  (LABEL_TAC "gl") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LINV; GROUP_MUL_RID; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:I->K. x IN group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K)))
             ==> (X:(I->K)->I->K) x IN group_carrier(FST V)`
  (LABEL_TAC "Xc") THENL
   [USE_THEN "Xl" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:I->K.
       a IN group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K))) /\
       b IN group_carrier(FST V) /\ c IN group_carrier(FST V) /\
       d IN group_carrier(FST V)
       ==> group_div (FST V) (group_mul (FST V) a b)
             (group_mul (FST V) c d) =
           group_mul (FST V) (group_div (FST V) a c)
             (group_div (FST V) b d)`
  (LABEL_TAC "rearr1") THENL
   [EXPAND_TAC "V" THEN SIMP_TAC[FREE_MODULE_DIV_MUL_REARRANGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:I->K.
       a IN group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K))) /\
       b IN group_carrier(FST V) /\ c IN group_carrier(FST V) /\
       d IN group_carrier(FST V)
       ==> group_mul (FST V) (group_div (FST V) a b)
             (group_mul (FST V) c (group_div (FST V) b d)) =
           group_div (FST V) (group_mul (FST V) a c) d`
  (LABEL_TAC "rearr2") THENL
   [EXPAND_TAC "V" THEN SIMP_TAC[FREE_MODULE_DIV_MUL_REARRANGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET;
                FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ; IN_CROSS] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "gl" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "Xc" (fun th -> ASM_SIMP_TAC[th]);
      REPEAT STRIP_TAC THEN
      USE_THEN "Xl" (fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP
        (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))
        (CONJ (ASSUME `(p1:I->K) IN group_carrier(FST(V:(I->K)
                         group#(K->(I->K)->I->K)))`)
              (ASSUME `(p1':I->K) IN group_carrier(FST(V:(I->K)
                         group#(K->(I->K)->I->K)))`)))]) THEN
      USE_THEN "rearr1" MATCH_MP_TAC THEN
      USE_THEN "Xc" (fun th -> ASM_SIMP_TAC[th]);
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                  IN_IMAGE; EXISTS_PAIR_THM] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THENL
       [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "gl" (fun th -> ASM_SIMP_TAC[th]) THEN
        USE_THEN "Xc" (fun th -> ASM_SIMP_TAC[th]);
        MAP_EVERY X_GEN_TAC [`x:I->K`; `y:I->K`] THEN STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`x:I->K`;
          `group_mul (FST(V:(I->K) group#(K->(I->K)->I->K))) (y:I->K)
             ((X:(I->K)->I->K) x)`] THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(X:(I->K)->I->K) x IN
          group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K)))`
        ASSUME_TAC THENL
         [USE_THEN "Xc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "gl" (fun th -> ASM_SIMP_TAC[th])];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(X:(I->K)->I->K) p1' IN
        group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K)))`
      ASSUME_TAC THENL
       [USE_THEN "Xc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `(X:(I->K)->I->K) p1'` o AP_TERM
       `group_mul (FST(V:(I->K) group#(K->(I->K)->I->K)))` o
       check (fun th -> is_eq(concl th) &&
         can (find_term (fun x -> is_const x &&
           fst(dest_const x) = "group_div")) (concl th))) THEN
      UNDISCH_THEN `(p1:I->K) = p1'` SUBST_ALL_TAC THEN
      USE_THEN "gl" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`t:W->W`; `x:I->K`; `y:I->K`] THEN STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  MP_TAC(ISPECL [`galois_group(r,w) (u:R->W)`;
                 `group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K)))`;
                 `act:(W->W)->(I->K)->I->K`; `t:W->W`; `x:I->K`]
    GROUP_ACTION_LINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "al" (STRIP_ASSUME_TAC o C MP (ASSUME
    `(t:W->W) IN group_carrier(galois_group(r,w) (u:R->W))`) o
    SPEC `t:W->W`) THEN
  SUBGOAL_THEN
   `(X:(I->K)->I->K) x IN
    group_carrier(FST(V:(I->K) group#(K->(I->K)->I->K))) /\
    (act:(W->W)->(I->K)->I->K) t x IN group_carrier(FST V)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "Xc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  USE_THEN "rearr2" MATCH_MP_TAC THEN
  USE_THEN "Xc" (fun th -> ASM_SIMP_TAC[th]));;

let FLAT_EXTENSION_PADIC_UNIT_ROOT_TRIVIAL = prove
 (`!p (c:C ring) h g (k:K ring) act z u.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ ring_char k = p /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t) /\
                 module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (z t)) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p)
         (prod_group (FST(free_module k {j:num | j < 2}))
                     (FST(free_module k {j:num | j < 2})))
         (\t (x,y). act t x,
                    group_mul (FST(free_module k {j:num | j < 2}))
                      (act t y) (z t (act t x))) /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                        (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> ?a. a IN ring_carrier k /\
                     z t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       z t v = SND(free_module k {j:num | j < 2}) a u) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> z t u = group_id(FST(free_module k {j:num | j < 2})))
        ==> !t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                       ==> t y = y) /\
                  (!b. b IN ring_carrier c /\ g b = &1 /\
                       (!s. s IN group_carrier
                                  (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (s y) y) < &1)
                            ==> s(ring_pow c b p) = ring_pow c b p)
                       ==> t b = b) /\
                  v IN group_carrier(FST(free_module k {j:num | j < 2}))
                  ==> act t v = v /\
                      z t v = group_id(FST(free_module k {j:num | j < 2}))`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  let USE_FACT lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) in
  let mvth th = MP (REWRITE_RULE[PAIR] (ISPECL
      [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
       `SND(V:(num->K) group#(K->(num->K)->num->K))`] th))
      (ASSUME `module (k:K ring) (V:(num->K) group#(K->(num->K)->num->K))`) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `hp = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p` THEN
  ABBREV_TAC `V = free_module (k:K ring) {j:num | j < 2}` THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let n = length ths in
    LABEL_TAC "O2b" (el (n-1) ths) THEN LABEL_TAC "O2a" (el (n-2) ths) THEN
    LABEL_TAC "O1" (el (n-3) ths) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list (n-3) ths))) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [flat_galois_module] o
    check (fun th -> has_const "flat_galois_module" th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(num->num->int->bool) ring`
   (X_CHOOSE_THEN `hs:(num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN
     `d:(num->num->int->bool)->
        ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->bool`
   (X_CHOOSE_THEN `e:(num->num->int->bool)->num->int->bool`
   (X_CHOOSE_THEN `i:(num->num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN `f:((num->num->int->bool)->C)->(num->K)#(num->K)`
     STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> has_const "hopf_algebra" th)) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool) ring`;
                 `hs:(num->int->bool)->num->num->int->bool`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->num->int->bool)->bool` STRIP_ASSUME_TAC)
      THEN
  ABBREV_TAC `Gal = group_carrier(galois_group(padic_integer_ring p,c)
                                    (hp:(num->int->bool)->C))` THEN
  ABBREV_TAC `P = hopf_points (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->num->num->int->bool,
                     hp:(num->int->bool)->C)` THEN
  ABBREV_TAC `G = hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->num->num->int->bool,
                     hp:(num->int->bool)->C) (d,e,i)` THEN
  ABBREV_TAC `EV = prod_group (FST(V:(num->K) group#(K->(num->K)->num->K)))
                              (FST V)` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool) ring`;
                 `c:C ring`; `hs:(num->int->bool)->num->num->int->bool`;
                 `hp:(num->int->bool)->C`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     num->int->bool)->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th -> has_const "group_isomorphism" th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fhom")
    (CONJUNCTS_THEN2 (LABEL_TAC "fimg") (LABEL_TAC "finj"))) THEN
  SUBGOAL_THEN `module (k:K ring) (V:(num->K) group#(K->(num->K)->num->K))`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[MODULE_FREE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN P ==> FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)
                     IN group_carrier(FST(V:(num->K)
                         group#(K->(num->K)->num->K))) /\
                   SND(f q) IN group_carrier(FST V)`
  (LABEL_TAC "fcar") THENL
   [X_GEN_TAC `q:(num->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "fhom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `q:(num->num->int->bool)->C`) THEN
    EXPAND_TAC "EV" THEN ASM_REWRITE_TAC[PROD_GROUP] THEN
    DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[GSYM PAIR]) THEN
    REWRITE_TAC[IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\ q IN P
          ==> (f:((num->num->int->bool)->C)->(num->K)#(num->K))
                (hopf_point_action s t q) =
              ((act:(C->C)->(num->K)->num->K) t (FST(f q)),
               group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                 (act t (SND(f q)))
                 ((z:(C->C)->(num->K)->num->K) t (act t (FST(f q)))))`
  (LABEL_TAC "fact") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `q:(num->num->int->bool)->C`] o
      check (fun th -> is_forall(concl th) &&
                       has_const "hopf_point_action" th &&
                       free_in `act:(C->C)->(num->K)->num->K` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN Gal
        ==> (!x. x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))
                 ==> (act:(C->C)->(num->K)->num->K) t x IN group_carrier(FST
                     V) /\
                     (z:(C->C)->(num->K)->num->K) t x IN group_carrier(FST V))
                         /\
            act t (group_id(FST V)) = group_id(FST V) /\
            z t (group_id(FST V)) = group_id(FST V) /\
            (!x y. x IN group_carrier(FST V) /\ y IN group_carrier(FST V)
                   ==> act t (group_mul (FST V) x y) =
                       group_mul (FST V) (act t x) (act t y) /\
                       z t (group_mul (FST V) x y) =
                       group_mul (FST V) (z t x) (z t y) /\
                       act t (group_div (FST V) x y) =
                       group_div (FST V) (act t x) (act t y) /\
                       z t (group_div (FST V) x y) =
                       group_div (FST V) (z t x) (z t y)) /\
            (!a x. a IN ring_carrier k /\ x IN group_carrier(FST V)
                   ==> act t (SND V a x) = SND V a (act t x) /\
                       z t (SND V a x) = SND V a (z t x))`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && has_const "module_homomorphism" th)) THEN
    ASM_REWRITE_TAC[] THEN
    (let mh f th = MP (REWRITE_RULE[PAIR] (ISPECL
      [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
       `SND(V:(num->K) group#(K->(num->K)->num->K))`; f]
      MODULE_HOMOMORPHISM_ENDO_CLAUSES)) th in
    DISCH_THEN(CONJUNCTS_THEN2
      (fun th -> MP_TAC(mh `(act:(C->C)->(num->K)->num->K) t` th))
      (fun th -> MP_TAC(mh `(z:(C->C)->(num->K)->num->K) t` th))) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((num->num->int->bool)->C)->(num->K)#(num->K)) (group_id G) =
    (group_id(FST(V:(num->K) group#(K->(num->K)->num->K))),group_id(FST V)) /\
    (!x y. x IN P /\ y IN P
           ==> f (group_div G x y) =
               (group_div (FST V) (FST(f x)) (FST(f y)),
                group_div (FST V) (SND(f x)) (SND(f y)))) /\
    (!q n. q IN P
           ==> f (group_pow G q n) =
               (SND V (ring_of_num k n) (FST(f q)),
                SND V (ring_of_num k n) (SND(f q))))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fhom" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    USE_THEN "fhom" (ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    USE_THEN "fhom" (ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "EV" THEN REWRITE_TAC[PROD_GROUP];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
          has_const "group_div" th && not(has_const "group_pow" th)
        then MP_TAC(SPECL [`x:(num->num->int->bool)->C`;
                           `y:(num->num->int->bool)->C`] th)
        else failwith "") THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "EV" THEN REWRITE_TAC[PROD_GROUP_DIV_COMPONENTS];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
          has_const "group_pow" th
        then MP_TAC(SPECL [`q:(num->num->int->bool)->C`; `n:num`] th)
        else failwith "") THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_FACT "fcar" [`q:(num->num->int->bool)->C`] THEN
      EXPAND_TAC "EV" THEN
      W(MP_TAC o PART_MATCH (lhand o rand) PROD_GROUP_POW_COMPONENTS o
        lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[PROD_GROUP] THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
        REWRITE_TAC[IN_CROSS] THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[PAIR_EQ] THEN
      MP_TAC(ISPECL [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
                     `SND(V:(num->K) group#(K->(num->K)->num->K))`]
        MODULE_OF_NUM_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  ABBREV_TAC `ku = {SND(V:(num->K) group#(K->(num->K)->num->K)) a u |
                    a IN ring_carrier k}` THEN
  SUBGOAL_THEN
   `(ku:(num->K)->bool) subgroup_of FST(V:(num->K)
       group#(K->(num->K)->num->K)) /\
    (!a x. a IN ring_carrier k /\ x IN ku ==> SND V a x IN ku) /\
    (!x. x IN ku ==> x IN group_carrier(FST V))`
  (LABEL_TAC "ku") THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
                   `SND(V:(num->K) group#(K->(num->K)->num->K))`; `u:num->K`]
      MODULE_SPAN_SING) THEN
    MP_TAC(ISPECL [`k:K ring`; `V:(num->K) group#(K->(num->K)->num->K)`;
                   `{u:num->K}`] SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `submodule k (V:(num->K) group#(K->(num->K)->num->K)) ku` THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[submodule] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[] THEN MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\ x IN ku
          ==> (act:(C->C)->(num->K)->num->K) t x IN ku`
  (LABEL_TAC "kuact") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC)) THEN
    USE_FACT "lin" [`t:C->C`] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && free_in `u:num->K` (concl th) &&
      not(has_const "ring_of_num" th) && not(has_const "group_mul" th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `ring_mul k a b:K` THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:K ring`; `V:(num->K) group#(K->(num->K)->num->K)`]
      MODULE_MUL_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `chi = \t:C->C. @n. !y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                           ==> t y = ring_pow c y n` THEN
  SUBGOAL_THEN
   `!t. t IN Gal
        ==> ring_homomorphism(c,c) t /\
            !y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                ==> t y = ring_pow c y ((chi:(C->C)->num) t)`
  (LABEL_TAC "chispec") THENL
   [X_GEN_TAC `t:C->C` THEN EXPAND_TAC "Gal" THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_automorphism c (t:C->C)` THEN
      SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi" THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t n. t IN Gal /\
          (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
               ==> t y = ring_pow c y n)
          ==> ring_of_num k n = ring_of_num (k:K ring) ((chi:(C->C)->num) t)`
  (LABEL_TAC "chiuniq") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `t:C->C`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "chispec" (MP_TAC o SPEC `t:C->C`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(FST(V:(num->K) group#(K->(num->K)->num->K))) /\
    (!x. x IN group_carrier(FST V) ==> SND V (ring_0 k) x = group_id(FST V)) /\
    (!a. a IN ring_carrier k ==> SND V a (group_id(FST V)) = group_id(FST V)) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier(FST V)
           ==> SND V a x IN group_carrier(FST V))`
  (LABEL_TAC "vfacts") THENL
   [REWRITE_TAC[mvth MODULE_IMP_ABELIAN_GROUP; mvth MODULE_0_SMUL;
                mvth MODULE_SMUL_ID] THEN
    SIMP_TAC[mvth MODULE_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          x IN ku
          ==> (act:(C->C)->(num->K)->num->K) t x =
              SND (V:(num->K) group#(K->(num->K)->num->K))
                  (ring_of_num k ((chi:(C->C)->num) t)) x`
  (LABEL_TAC "kuchi") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    USE_THEN "lin" (fun th -> MP_TAC(CONJUNCT1(MP (SPECL [`a:K`; `u:num->K`]
      (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPEC `t:C->C` th)
        (ASSUME `(t:C->C) IN Gal`))))))) (CONJ (ASSUME `(a:K) IN ring_carrier
            k`)
        (ASSUME `(u:num->K) IN group_carrier
                   (FST(V:(num->K) group#(K->(num->K)->num->K)))`))))) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "chispec" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `(chi:(C->C)->num) t`] o
      check (fun th -> is_forall(concl th) && has_const "ring_of_num" th &&
                       free_in `u:num->K` (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(mvth MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))
          ==> group_div (FST V) ((act:(C->C)->(num->K)->num->K) t x) x IN ku`
  (LABEL_TAC "dispku") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `x:num->K`] o check (fun th ->
      is_forall(concl th) && has_const "group_mul" th &&
      free_in `u:num->K` (concl th) && not(has_const "ring_of_num" th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `SND(V:(num->K) group#(K->(num->K)->num->K)) a u IN
                  group_carrier(FST V)` ASSUME_TAC THENL
     [MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`FST(V:(num->K) group#(K->(num->K)->num->K))`;
                   `group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                      x (SND V a u)`; `x:num->K`;
                   `SND(V:(num->K) group#(K->(num->K)->num->K)) a u`]
      ABELIAN_GROUP_DIV_EQ) THEN
    REWRITE_TAC[mvth MODULE_IMP_ABELIAN_GROUP] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\ x IN ku
          ==> (z:(C->C)->(num->K)->num->K) t x IN ku`
  (LABEL_TAC "zku") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC)) THEN
    USE_FACT "lin" [`t:C->C`] THEN
    USE_THEN "O1" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `ring_mul k a b:K` THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:K ring`; `V:(num->K) group#(K->(num->K)->num->K)`]
      MODULE_MUL_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          x IN ku
          ==> (z:(C->C)->(num->K)->num->K) t x =
              group_id(FST(V:(num->K) group#(K->(num->K)->num->K)))`
  (LABEL_TAC "zku0") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    USE_FACT "lin" [`t:C->C`] THEN ASM_SIMP_TAC[] THEN
    USE_THEN "O2b" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "vfacts" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))
          ==> (z:(C->C)->(num->K)->num->K) t x IN ku`
  (LABEL_TAC "zdisp") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "O2a" (MP_TAC o SPECL [`t:C->C`; `x:num->K`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC)] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = {q | q IN P /\
             FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q) IN ku /\
             SND(f q) IN ku}` THEN
  SUBGOAL_THEN `(N:((num->num->int->bool)->C)->bool) subgroup_of G`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `N = {x | x IN group_carrier G /\
               (f:((num->num->int->bool)->C)->(num->K)#(num->K)) x IN
               ku CROSS ku}`
    SUBST1_TAC THENL
     [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[IN_CROSS_FST_SND]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `EV:((num->K)#(num->K)) group` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "EV" THEN REWRITE_TAC[CROSS_SUBGROUP_OF_PROD_GROUP] THEN
    USE_THEN "ku" (fun th -> REWRITE_TAC[CONJUNCT1 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN P ==> group_pow G q p = group_id G:(num->num->int->bool)->C`
  (LABEL_TAC "pkill") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "finj" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_carrier G:((num->num->int->bool)->C)->bool = P`))
      THEN ASM_SIMP_TAC[GROUP_POW];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_carrier G:((num->num->int->bool)->C)->bool = P`))
      THEN REWRITE_TAC[GROUP_ID];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      concl th = `(f:((num->num->int->bool)->C)->(num->K)#(num->K))
                    (group_id G) =
                  (group_id(FST(V:(num->K) group#(K->(num->K)->num->K))),
                   group_id(FST V))`)) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(q:(num->num->int->bool)->C) IN P`)]) o check (fun th ->
        is_forall(concl th) && has_const "group_pow" th &&
        has_const "ring_of_num" th)) THEN
    MP_TAC(ISPEC `k:K ring` RING_OF_NUM_CHAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_FACT "fcar" [`q:(num->num->int->bool)->C`] THEN
    USE_THEN "vfacts" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\ q IN P
          ==> hopf_point_action s (t:C->C)
                (q:(num->num->int->bool)->C) IN P`
  (LABEL_TAC "hpaP") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `P:((num->num->int->bool)->C)->bool` &&
      has_const "hopf_points" th)) THEN
    MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\ q IN N
          ==> hopf_point_action s (t:C->C)
                (q:(num->num->int->bool)->C) IN N`
  (LABEL_TAC "Nstab") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    USE_THEN "hpaP" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(t:C->C) IN Gal`)
      (ASSUME `(q:(num->num->int->bool)->C) IN P`))]) THEN
    USE_THEN "fact" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(t:C->C) IN Gal`)
      (ASSUME `(q:(num->num->int->bool)->C) IN P`))]) THEN
    CONJ_TAC THENL
     [USE_THEN "kuact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    USE_THEN "ku" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    CONJ_TAC THENL
     [USE_THEN "kuact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "zku" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "kuact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          q IN N
          ==> hopf_point_action s (t:C->C) (q:(num->num->int->bool)->C) =
              group_pow G q ((chi:(C->C)->num) t)`
  (LABEL_TAC "Nchi") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "finj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "hpaP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_carrier G:((num->num->int->bool)->C)->bool = P`))
      THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "fact" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(t:C->C) IN Gal`)
      (ASSUME `(q:(num->num->int->bool)->C) IN P`))]) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(q:(num->num->int->bool)->C) IN P`)]) o check (fun th ->
        is_forall(concl th) && has_const "group_pow" th &&
        has_const "ring_of_num" th)) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    SUBGOAL_THEN
     `(act:(C->C)->(num->K)->num->K) t
        (FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)) IN ku`
    ASSUME_TAC THENL
     [USE_THEN "kuact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "zku0" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(t:C->C) IN Gal`) (CONJ
      (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                   ==> g(ring_sub c ((t:C->C) y) y) < &1`)
      (ASSUME `(act:(C->C)->(num->K)->num->K) t
        (FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)) IN ku`)))])
    THEN
    SUBGOAL_THEN
     `(act:(C->C)->(num->K)->num->K) t
        (SND((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)) IN ku`
    ASSUME_TAC THENL
     [USE_THEN "kuact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:(C->C)->(num->K)->num->K) t
        (SND((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)) IN
      group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))`
    ASSUME_TAC THENL
     [USE_THEN "ku" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP GROUP_MUL_RID (ASSUME
     `(act:(C->C)->(num->K)->num->K) t
        (SND((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)) IN
      group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))`)] THEN
    CONJ_TAC THEN USE_THEN "kuchi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          q IN P
          ==> group_div G (hopf_point_action s (t:C->C) q)
                (q:(num->num->int->bool)->C) IN N`
  (LABEL_TAC "Ndisp") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `hopf_point_action s (t:C->C) (q:(num->num->int->bool)->C) IN P`
    ASSUME_TAC THENL
     [USE_THEN "hpaP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_carrier G:((num->num->int->bool)->C)->bool = P`))
      THEN MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `hopf_point_action s (t:C->C) (q:(num->num->int->bool)->C) IN P`)
      (ASSUME `(q:(num->num->int->bool)->C) IN P`))]) o check (fun th ->
        is_forall(concl th) && has_const "group_div" th &&
        not(has_const "group_pow" th) &&
        not(has_const "group_carrier" th))) THEN
    USE_THEN "fact" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(t:C->C) IN Gal`)
      (ASSUME `(q:(num->num->int->bool)->C) IN P`))]) THEN
    USE_THEN "fcar" (STRIP_ASSUME_TAC o C MP
      (ASSUME `(q:(num->num->int->bool)->C) IN P`) o
      SPEC `q:(num->num->int->bool)->C`) THEN
    CONJ_TAC THENL
     [USE_THEN "dispku" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "lin" (fun th ->
      let th1 = CONJUNCT1(MATCH_MP th (ASSUME `(t:C->C) IN Gal`)) in
      STRIP_ASSUME_TAC(MATCH_MP th1 (ASSUME
       `SND((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q) IN
        group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th1 (ASSUME
       `FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q) IN
        group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))`))) THEN
    SUBGOAL_THEN
     `(z:(C->C)->(num->K)->num->K) t
        ((act:(C->C)->(num->K)->num->K) t
          (FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q))) IN ku`
    ASSUME_TAC THENL
     [USE_THEN "zdisp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (FST(V:(num->K) group#(K->(num->K)->num->K)))
        ((act:(C->C)->(num->K)->num->K) t
          (SND((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)))
        (SND(f q)) IN ku`
    ASSUME_TAC THENL
     [USE_THEN "dispku" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:(C->C)->(num->K)->num->K) t
        ((act:(C->C)->(num->K)->num->K) t
          (FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q))) IN
      group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))`
    ASSUME_TAC THENL
     [USE_THEN "ku" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(fun (asl,w) ->
      let lhs_div = lhand w in
      let a2 = lhand(lhand lhs_div) and ww = rand(lhand lhs_div)
      and y2 = rand lhs_div in
      let vg = `FST(V:(num->K) group#(K->(num->K)->num->K))` in
      let mul = `group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))`
      and dv = `group_div (FST(V:(num->K) group#(K->(num->K)->num->K)))` in
      SUBGOAL_THEN
       (mk_eq(lhs_div, mk_comb(mk_comb(mul, mk_comb(mk_comb(dv,a2),y2)),ww)))
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [vg; mk_comb(mk_comb(mul,a2),ww); y2;
                       mk_comb(mk_comb(mul, mk_comb(mk_comb(dv,a2),y2)),ww)]
          ABELIAN_GROUP_DIV_EQ) THEN
        USE_THEN "vfacts" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
          TRY(MATCH_MP_TAC GROUP_DIV THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        W(fun (asl,w') -> MP_TAC(ISPECL [vg; y2;
            mk_comb(mk_comb(dv,a2),y2); ww] GROUP_MUL_ASSOC)) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_DIV THEN CONJ_TAC) THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN
        USE_THEN "vfacts" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC]) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    USE_THEN "ku" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:(num->num->int->bool) ring`;
                 `hs:(num->int->bool)->num->num->int->bool`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     num->int->bool)->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`;
                 `b:(num->num->int->bool)->bool`;
                 `N:((num->num->int->bool)->C)->bool`; `chi:(C->C)->num`]
    HOPF_POINTS_PADIC_INERTIA_KUMMER_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "chispec" (MATCH_MP_TAC o CONJUNCT2 o
      C MP (ASSUME `(t:C->C) IN Gal`) o SPEC `t:C->C`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "Uprop") (LABEL_TAC "Ufix")))) THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `v:num->K`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tunits")
      ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!q. q IN P
        ==> hopf_point_action s (t:C->C) (q:(num->num->int->bool)->C) = q`
  (LABEL_TAC "tfix") THENL
   [USE_THEN "Ufix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "Uprop" (STRIP_ASSUME_TAC o C MP (ASSUME `(y:C) IN U`) o
      SPEC `y:C`) THEN
    USE_THEN "tunits" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. q IN P /\
        (f:((num->num->int->bool)->C)->(num->K)#(num->K)) q =
        (v,group_id(FST(V:(num->K) group#(K->(num->K)->num->K))))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fimg" (MP_TAC o REWRITE_RULE[EXTENSION]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `(v:num->K,group_id(FST(V:(num->K) group#(K->(num->K)->num->K))))`) THEN
    EXPAND_TAC "EV" THEN REWRITE_TAC[PROD_GROUP; IN_CROSS; IN_IMAGE] THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "tfix" (MP_TAC o AP_TERM
    `f:((num->num->int->bool)->C)->(num->K)#(num->K)` o
    C MP (ASSUME `(q:(num->num->int->bool)->C) IN P`) o
    SPEC `q:(num->num->int->bool)->C`) THEN
  USE_THEN "fact" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `(t:C->C) IN Gal`)
    (ASSUME `(q:(num->num->int->bool)->C) IN P`))]) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "lin" (fun th ->
    let th1 = MATCH_MP th (ASSUME `(t:C->C) IN Gal`) in
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 th1)] THEN
    ASSUME_TAC(CONJUNCT2(MATCH_MP (CONJUNCT1 th1)
      (ASSUME `(v:num->K) IN
               group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))`))))
  THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

let FLAT_EXTENSION_PADIC_ORDINARY_UNIT = prove
 (`!p (c:C ring) h g (k:K ring) act z u t0 n0.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ ring_char k = p /\
        group_action (galois_group(padic_integer_ring p,c)
                       (h o padic_integer_inclusion p))
         (group_carrier(FST(free_module k {j:num | j < 2}))) act /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t) /\
                 module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (z t)) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p)
         (prod_group (FST(free_module k {j:num | j < 2}))
                     (FST(free_module k {j:num | j < 2})))
         (\t (x,y). act t x,
                    group_mul (FST(free_module k {j:num | j < 2}))
                      (act t y) (z t (act t x))) /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                        (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u) /\
        t0 IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t0 y) y) < &1) /\
        (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
             ==> t0 y = ring_pow c y n0) /\
        ~((n0 == 1) (mod p))
        ==> ?X. module_homomorphism k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2}) X /\
                (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p))
                     ==> ?a. a IN ring_carrier k /\
                             group_mul (FST(free_module k {j:num | j < 2}))
                              (z t u)
                              (group_div (FST(free_module k {j:num | j < 2}))
                                (act t (X (act (group_inv
                                  (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) t) u)))
                                (X u)) =
                             SND(free_module k {j:num | j < 2}) a u) /\
                (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                           (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       v IN group_carrier(FST(free_module k {j:num | j < 2}))
                       ==> ?a. a IN ring_carrier k /\
                               group_mul (FST(free_module k {j:num | j < 2}))
                                (z t v)
                                (group_div (FST(free_module k {j:num | j < 2}))
                                  (act t (X (act (group_inv
                                    (galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) t) v)))
                                  (X v)) =
                               SND(free_module k {j:num | j < 2}) a u) /\
                (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1)
                     ==> group_mul (FST(free_module k {j:num | j < 2}))
                          (z t u)
                          (group_div (FST(free_module k {j:num | j < 2}))
                            (act t (X (act (group_inv
                              (galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) t) u)))
                            (X u)) =
                         group_id(FST(free_module k {j:num | j < 2}))) /\
                (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                           (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                            ==> t y = y) /\
                       (!b. b IN ring_carrier c /\ g b = &1 /\
                            (!s. s IN group_carrier
                                       (galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                                 (!y. y IN ring_carrier c /\ g y <= &1
                                      ==> g(ring_sub c (s y) y) < &1)
                                 ==> s(ring_pow c b p) = ring_pow c b p)
                            ==> t b = b) /\
                       v IN group_carrier(FST(free_module k {j:num | j < 2}))
                       ==> act t v = v /\
                           group_mul (FST(free_module k {j:num | j < 2}))
                            (z t v)
                            (group_div (FST(free_module k {j:num | j < 2}))
                              (act t (X (act (group_inv
                                (galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) t) v)))
                              (X v)) =
                           group_id(FST(free_module k {j:num | j < 2})))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FLAT_EXTENSION_PADIC_ORDINARY_SHEAR) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `X:(num->K)->num->K` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_conj(concl th) && free_in `t0:C->C` (concl th))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
                 `\t v. group_mul (FST(free_module k {j:num | j < 2}))
                         ((z:(C->C)->(num->K)->num->K) t v)
                         (group_div (FST(free_module k {j:num | j < 2}))
                           ((act:(C->C)->(num->K)->num->K) t
                             ((X:(num->K)->num->K)
                               (act (group_inv
                                 (galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) t) v)))
                           (X v))`;
                 `u:num->K`] FLAT_EXTENSION_PADIC_UNIT_ROOT_TRIVIAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME
      `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                      padic_integer_inclusion p))`) o SPEC `t:C->C` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun x -> is_const x &&
          fst(dest_const x) = "module_homomorphism")) (concl th))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module_homomorphism k
        (free_module k {j:num | j < 2},free_module k {j | j < 2})
        ((act:(C->C)->(num->K)->num->K)
          (group_inv (galois_group(padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p)) t))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC
       `group_inv (galois_group(padic_integer_ring p,c)
          ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)) (t:C->C)` o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun x -> is_const x &&
            fst(dest_const x) = "module_homomorphism")) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL_GEN THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_DIV THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `free_module (k:K ring) {j:num | j < 2}` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `free_module (k:K ring) {j:num | j < 2}` THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC FLAT_EXTENSION_COBOUNDARY THEN ASM_REWRITE_TAC[]]);;
