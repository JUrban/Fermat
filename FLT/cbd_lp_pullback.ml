(* ========================================================================= *)
(* cbd_lp_pullback.ml -- general lemmas for the designated partners at       *)
(* unramified primes (Langlands-Tunnell). Nothing here mentions the notions  *)
(* of the proof. It is a file of its own so that                             *)
(* FLT/cbd_lp_transport.ml can load it without the assembly                  *)
(* FLT/cbd_lp_partner.ml.                                                    *)
(*                                                                           *)
(* 1. Hecke algebras of a pair (G,u) under a group isomorphism t of G onto   *)
(*    G', in                                                                 *)
(*    pullback form: for f on G' the pullback is (\x. if x IN group_carrier  *)
(*    G then f(t x) else ring_0 r0).                                         *)
(*    GROUP_HOMOMORPHISM_IMAGE_LEFT_COSET  the image of a left coset;        *)
(*    HECKE_CONVOLUTION_REPRESENTATIVES    the convolution of two Hecke      *)
(*      functions computed with ANY system of representatives of the left    *)
(*      cosets (the definition uses the choice operator);                    *)
(*    HECKE_FUNCTIONS_PULLBACK    Hecke functions for (G',IMAGE t u) pull    *)
(*      back to Hecke functions for (G,u);                                   *)
(*    HECKE_INDICATOR_PULLBACK    the indicator of the double coset of t g   *)
(*      pulls back to that of g;                                             *)
(*    HECKE_CONVOLUTION_PULLBACK  the pullback of a convolution is the       *)
(*      convolution of the pullbacks (cosets of u correspond to cosets of    *)
(*      IMAGE t u; the summands do not depend on the representatives).       *)
(* 2. Products over lists and powers in a commutative monoid given by a set  *)
(*    S, an operation op and a unit e:                                       *)
(*    ITLIST_EQ_MEM, COMMUTATIVE_MONOID_INTERCHANGE, _RIGHT_COMM,            *)
(*    ITLIST_IN_MONOID, ITER_IN_MONOID, ITER_MONOID_MUL ((x y)^n = x^n y^n), *)
(*    ITLIST_MONOID_MUL_CONST (prod (A q c) = (prod A q) c^(length)),        *)
(*    ITER_MONOID_ITLIST ((prod P i)^n = prod (P i)^n), ITLIST_MONOID_MUL    *)
(*    (prod (A q B q) = (prod A q) (prod B q)). The tactic                   *)
(*    cbdlp2_monoid_tac assumes the hypotheses except associativity and      *)
(*    commutativity (with both among the assumptions the simplifier loops).  *)
(* 3. FINITE_SET_OF_DISTINCT_LIST: a finite set is the set of                *)
(*    a list without repetitions whose length is its cardinality.            *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

(* FLT/localgl2.ml is loaded before Multivariate/complex_algebra.ml:         *)
(* the latter leaves the complex numbers as the preferred type of the        *)
(* arithmetic operations, and Multivariate/topology.ml, which the former     *)
(* loads, does not load in that state.                                       *)

let cbd_lp_pullback_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "FLT/localgl2.ml";;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
type_invention_error := true;;

let cbd_lp_pullback_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Hecke functions, indicators of double cosets and the convolution are      *)
(* transported by a group isomorphism that maps the subgroup onto the        *)
(* subgroup (pullback form).                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_IMAGE_LEFT_COSET = prove
 (`!(G:A group) (G':B group) (t:A->B) u x.
        group_homomorphism (G,G') t /\ u SUBSET group_carrier G /\
        x IN group_carrier G
        ==> IMAGE t (left_coset G x u) = left_coset G' (t x) (IMAGE t u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET] THEN
  STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SIMP_TAC[o_THM]);;

let HECKE_CONVOLUTION_REPRESENTATIVES = prove
 (`!(G:A group) u (r0:R ring) f1 f2 (rp:(A->bool)->A) x.
        u subgroup_of G /\
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0 /\
        x IN group_carrier G /\
        (!y. y IN group_carrier G
             ==> rp(left_coset G y u) IN left_coset G y u)
        ==> hecke_convolution G u r0 f1 f2 x =
            ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
              (\c. ring_mul r0 (f1(rp c))
                     (f2(group_mul G (group_inv G (rp c)) x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[hecke_convolution] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `!z:A. z IN left_coset G y u
          ==> ring_mul r0 ((f1:A->R) z)
                (f2(group_mul G (group_inv G z) x)) =
              ring_mul r0 (f1 y) (f2(group_mul G (group_inv G y) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN group_carrier G /\ group_inv G b IN u`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    BINOP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_inv G b) (group_inv G y)) x:A =
      group_mul G (group_inv G b) (group_mul G (group_inv G y) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN left_coset G y u`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let HECKE_FUNCTIONS_PULLBACK = prove
 (`!(G:A group) (G':B group) (t:A->B) u (r0:R ring) f.
        group_isomorphism (G,G') t /\ u subgroup_of G /\
        f IN hecke_functions G' (IMAGE t u) r0
        ==> (\x. if x IN group_carrier G then f(t x) else ring_0 r0) IN
            hecke_functions G u r0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms; LEFT_IMP_EXISTS_THM;
              IMP_CONJ] THEN
  X_GEN_TAC `s:B->A` THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  UNDISCH_TAC `group_homomorphism (G:A group,G':B group) t` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE] th)) THEN
  UNDISCH_TAC `(f:B->R) IN hecke_functions G' (IMAGE (t:A->B) u) r0` THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE] THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    SIMP_TAC[];
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    MATCH_MP_TAC(SMT[FINITE_IMAGE_INJ_EQ]
     `!s:(A->bool)->bool.
          (?f:(A->bool)->(B->bool).
               (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
                    FINITE(IMAGE f s))
          ==> FINITE s`) THEN
    EXISTS_TAC `IMAGE (t:A->B)` THEN CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN DISCH_TAC THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o AP_TERM `IMAGE (s:B->A)`) THEN
      REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE; o_THM] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(t:A->B) x` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_LEFT_COSET THEN
    ASM_REWRITE_TAC[SUBSET]]);;

let HECKE_INDICATOR_PULLBACK = prove
 (`!(G:A group) (G':B group) (t:A->B) u (r0:R ring) g.
        group_isomorphism (G,G') t /\ u subgroup_of G /\
        g IN group_carrier G
        ==> (\x. if x IN group_carrier G
                 then hecke_indicator G' (IMAGE t u) r0 (t g) (t x)
                 else ring_0 r0) =
            hecke_indicator G u r0 g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms; LEFT_IMP_EXISTS_THM;
              IMP_CONJ] THEN
  X_GEN_TAC `s:B->A` THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  UNDISCH_TAC `group_homomorphism (G:A group,G':B group) t` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `(!x:A. x IN group_setmul G (right_coset G u g) u <=>
           ?a b. a IN u /\ b IN u /\
                 x = group_mul G (group_mul G a g) b) /\
    (!y:B. y IN group_setmul G' (right_coset G' (IMAGE (t:A->B) u) (t g))
                  (IMAGE t u) <=>
           ?a b. a IN u /\ b IN u /\
                 y = group_mul G' (group_mul G' (t a) (t g)) (t b))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_indicator] THEN X_GEN_TAC `x:A` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(a:A) IN u` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(b:A) IN u` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G' (group_mul G' ((t:A->B) a) (t g)) (t b) =
      t(group_mul G (group_mul G a g) b)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `s:B->A`) THEN ASM_SIMP_TAC[GROUP_MUL];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[GROUP_MUL]]);;

let HECKE_CONVOLUTION_PULLBACK = prove
 (`!(G:A group) (G':B group) (t:A->B) u (r0:R ring) f1 f2.
        group_isomorphism (G,G') t /\ u subgroup_of G /\
        f1 IN hecke_functions G' (IMAGE t u) r0 /\
        f2 IN hecke_functions G' (IMAGE t u) r0
        ==> (\x. if x IN group_carrier G
                 then hecke_convolution G' (IMAGE t u) r0 f1 f2 (t x)
                 else ring_0 r0) =
            hecke_convolution G u r0
              (\x. if x IN group_carrier G then f1(t x) else ring_0 r0)
              (\x. if x IN group_carrier G then f2(t x) else ring_0 r0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `t:A->B`; `u:A->bool`;
                 `r0:R ring`; `f1:B->R`] HECKE_FUNCTIONS_PULLBACK) THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `t:A->B`; `u:A->bool`;
                 `r0:R ring`; `f2:B->R`] HECKE_FUNCTIONS_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphism]) THEN
  REWRITE_TAC[group_isomorphisms; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `s:B->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  UNDISCH_TAC `group_homomorphism (G:A group,G':B group) t` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE] th)) THEN
  UNDISCH_TAC `group_homomorphism (G':B group,G:A group) s` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?z. z IN left_coset G y u /\ z IN group_carrier G /\
                  (@y'. y' IN IMAGE (t:A->B) (left_coset G y u)) = t z`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(@y'. y' IN IMAGE (t:A->B) (left_coset G y u)) IN
      IMAGE t (left_coset G y u)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `(t:A->B) y` THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:A) IN left_coset G y u` THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
   [ALL_TAC; ASM_REWRITE_TAC[hecke_convolution]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `r0:R ring`;
    `\x:A. if x IN group_carrier G then (f1:B->R)((t:A->B) x)
           else ring_0 r0`;
    `\x:A. if x IN group_carrier G then (f2:B->R)((t:A->B) x)
           else ring_0 r0`;
    `\c:A->bool. (s:B->A)(@y'. y' IN IMAGE (t:A->B) c)`; `x:A`]
   HECKE_CONVOLUTION_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[hecke_convolution] THEN
  SUBGOAL_THEN
   `{left_coset G' y (IMAGE (t:A->B) u) | y | y IN group_carrier G'} =
    IMAGE (IMAGE t) {left_coset G y u | y | y IN group_carrier G}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `group_carrier G' = IMAGE (t:A->B) (group_carrier G)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_LEFT_COSET THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y1:A` THEN DISCH_TAC THEN X_GEN_TAC `y2:A` THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `IMAGE (s:B->A)`) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC; o_THM] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Products over lists and powers in a commutative monoid on a set S         *)
(* (operation op, unit e).                                                   *)
(* ------------------------------------------------------------------------- *)

let ITLIST_EQ_MEM = prove
 (`!(f:A->B->B) g l u.
        (!x acc. MEM x l ==> f x acc = g x acc)
        ==> ITLIST f l u = ITLIST g l u`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let COMMUTATIVE_MONOID_INTERCHANGE = prove
 (`!(op:X->X->X) S.
        (!x y. x IN S /\ y IN S ==> op x y IN S) /\
        (!x y z. x IN S /\ y IN S /\ z IN S
                 ==> op x (op y z) = op (op x y) z) /\
        (!x y. x IN S /\ y IN S ==> op x y = op y x)
        ==> !a b c d. a IN S /\ b IN S /\ c IN S /\ d IN S
                      ==> op (op a b) (op c d) = op (op a c) (op b d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    let asc = CONJUNCT1 th and com = CONJUNCT2 th in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(op:X->X->X) b (op c d) = op c (op b d)` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(op:X->X->X) (op b c) d` THEN CONJ_TAC THENL
       [MATCH_MP_TAC asc THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(op:X->X->X) (op c b) d` THEN CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC com THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC asc THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(op:X->X->X) (op a b) (op c d) = op a (op b (op c d)) /\
      op (op a c) (op b d) = op a (op c (op b d))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC asc THEN
      ASM_SIMP_TAC[];
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC])));;

let ITLIST_IN_MONOID = prove
 (`!(op:X->X->X) S (fq:A->X) l u.
        (!x y. x IN S /\ y IN S ==> op x y IN S) /\
        (!q. MEM q l ==> fq q IN S) /\ u IN S
        ==> ITLIST (\q acc. op (fq q) acc) l u IN S`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let ITER_IN_MONOID = prove
 (`!(op:X->X->X) S e x n.
        (!x y. x IN S /\ y IN S ==> op x y IN S) /\ e IN S /\ x IN S
        ==> ITER n (op x) e IN S`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The parts of the hypothesis "S is a commutative monoid under op with     *)
(* unit e" (closure, associativity, commutativity, unit, left unit law) and  *)
(* a tactic that assumes all of them but associativity and commutativity    *)
(* (which make the simplifier loop) and hands on the whole hypothesis and   *)
(* the interchange law.                                                      *)

let cbdlp2_monoid_tac (ttac:thm->thm->tactic) : tactic =
  DISCH_THEN(fun th ->
    let cl = CONJUNCT1 th and r1 = CONJUNCT2 th in
    let asc = CONJUNCT1 r1 and r2 = CONJUNCT2 r1 in
    let com = CONJUNCT1 r2 and r3 = CONJUNCT2 r2 in
    let inter =
      MATCH_MP COMMUTATIVE_MONOID_INTERCHANGE (CONJ cl (CONJ asc com)) in
    ASSUME_TAC cl THEN STRIP_ASSUME_TAC r3 THEN ttac th inter);;

let ITER_MONOID_MUL = prove
 (`!(op:X->X->X) S e.
        (!x y. x IN S /\ y IN S ==> op x y IN S) /\
        (!x y z. x IN S /\ y IN S /\ z IN S
                 ==> op x (op y z) = op (op x y) z) /\
        (!x y. x IN S /\ y IN S ==> op x y = op y x) /\
        e IN S /\ (!x. x IN S ==> op e x = x)
        ==> !x y n. x IN S /\ y IN S
                    ==> ITER n (op (op x y)) e =
                        op (ITER n (op x) e) (ITER n (op y) e)`,
  REPEAT GEN_TAC THEN cbdlp2_monoid_tac (fun th inter ->
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
    STRIP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC inter THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC ITER_IN_MONOID THEN ASM_REWRITE_TAC[]));;

let ITLIST_MONOID_MUL_CONST = prove
 (`!(op:X->X->X) S e.
        (!x y. x IN S /\ y IN S ==> op x y IN S) /\
        (!x y z. x IN S /\ y IN S /\ z IN S
                 ==> op x (op y z) = op (op x y) z) /\
        (!x y. x IN S /\ y IN S ==> op x y = op y x) /\
        e IN S /\ (!x. x IN S ==> op e x = x)
        ==> !(A:Q->X) c l.
                c IN S /\ (!q. MEM q l ==> A q IN S)
                ==> ITLIST (\q acc. op (op (A q) c) acc) l e =
                    op (ITLIST (\q acc. op (A q) acc) l e)
                       (ITER (LENGTH l) (op c) e)`,
  REPEAT GEN_TAC THEN cbdlp2_monoid_tac (fun th inter ->
    GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ITLIST; LENGTH; ITER; MEM] THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(A:Q->X) h IN S /\ (!q. MEM q t ==> A q IN S)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC inter THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ITLIST_IN_MONOID THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ITER_IN_MONOID THEN ASM_REWRITE_TAC[]]));;

let ITER_MONOID_ITLIST = prove
 (`!(op:X->X->X) S e.
        (!x y. x IN S /\ y IN S ==> op x y IN S) /\
        (!x y z. x IN S /\ y IN S /\ z IN S
                 ==> op x (op y z) = op (op x y) z) /\
        (!x y. x IN S /\ y IN S ==> op x y = op y x) /\
        e IN S /\ (!x. x IN S ==> op e x = x)
        ==> !(P:I->X) n l.
                (!i. MEM i l ==> P i IN S)
                ==> ITER n (op (ITLIST (\i z. op (P i) z) l e)) e =
                    ITLIST (\i z. op (ITER n (op (P i)) e) z) l e`,
  REPEAT GEN_TAC THEN cbdlp2_monoid_tac (fun th inter ->
    GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ITLIST; MEM] THENL
     [SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(P:I->X) h IN S /\ (!i. MEM i t ==> P i IN S)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MATCH_MP ITER_MONOID_MUL th) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ITLIST_IN_MONOID THEN ASM_REWRITE_TAC[]));;

let COMMUTATIVE_MONOID_RIGHT_COMM = prove
 (`!(op:X->X->X) S.
        (!x y. x IN S /\ y IN S ==> op x y IN S) /\
        (!x y z. x IN S /\ y IN S /\ z IN S
                 ==> op x (op y z) = op (op x y) z) /\
        (!x y. x IN S /\ y IN S ==> op x y = op y x)
        ==> !a b c. a IN S /\ b IN S /\ c IN S
                    ==> op (op a b) c = op (op a c) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    let asc = CONJUNCT1 th and com = CONJUNCT2 th in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(op:X->X->X) a (op b c)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC asc THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(op:X->X->X) a (op c b)` THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC com THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC asc THEN ASM_REWRITE_TAC[]])));;

(* ------------------------------------------------------------------------- *)
(* A finite set is the set of a list without repetitions.                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_SET_OF_DISTINCT_LIST = prove
 (`!s:A->bool.
        FINITE s
        ==> ?l. set_of_list l = s /\ PAIRWISE (\x y. ~(x = y)) l /\
                LENGTH l = CARD s`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `[]:A list` THEN
    REWRITE_TAC[set_of_list; PAIRWISE; LENGTH; CARD_CLAUSES];
    MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `l:A list` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `CONS (x:A) l` THEN
    ASM_SIMP_TAC[set_of_list; PAIRWISE; GSYM ALL_MEM; LENGTH;
                 CARD_CLAUSES] THEN
    X_GEN_TAC `y:A` THEN REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN
    ASM_MESON_TAC[]]);;

the_interface := cbd_lp_pullback_saved_interface;;
type_invention_error := cbd_lp_pullback_saved_tie;;
