(* ========================================================================= *)
(* Fontaine's property and the Kummer form of his ramification bound for     *)
(* finite flat group schemes killed by p over Z_p.                           *)
(*                                                                           *)
(* The setting is the p-adic side of the flat deformation theory: p a prime, *)
(* c an algebraically closed field that is algebraic over Q_p along h, g a   *)
(* nonarchimedean absolute value of c whose unit ball is the integral        *)
(* closure of Z_p; the inertia consists of the t in Gal(c/Q_p) with          *)
(* |t y - y| < 1 on the unit ball. (s,hs,d,e,i) is a cocommutative Hopf      *)
(* algebra over Z_p, finite and flat, all of whose points in c are killed by *)
(* p. z0 is a root of p of an order prime to p, M the field fixed by the     *)
(* inertia elements that fix z0 (FLT/padic_tame_level.ml), N the field       *)
(* fixed by those that also fix the points.                                  *)
(*                                                                           *)
(* The file follows Fontaine (Il n'y a pas de variete abelienne sur Z,       *)
(* Invent. Math. 81 (1985)) at level one, with the lifting lemma of          *)
(* FLT/hopf_point_lifting.ml in the place of smooth resolutions:             *)
(*  - a ring homomorphism from the integers of the field L of the points     *)
(*    into the integers of a subfield E modulo a ball of radius less than    *)
(*    |p|^(p/(p-1)) puts L inside E (FLAT_POINTS_FONTAINE_PROPERTY): the     *)
(*    homomorphism sends a point to a point modulo the ball, which lifts to  *)
(*    a point over E, and distinct points have distinct lifts;               *)
(*  - the change of the uniformizer z0 |-> z0 (1 + eta) extends to the       *)
(*    integers of N modulo the ball of radius |p| |eta|, and so keeps the    *)
(*    p-th powers of N (FLAT_POINTS_TWIST_HOMOMORPHISM, _TWIST_PTH_POWER);   *)
(*  - an element of M that is a p-th power in N is a p-th power of M times a *)
(*    unit congruent to 1 modulo z0^(e-1), e the order of z0                 *)
(*    (FLAT_POINTS_KUMMER_LEVEL): otherwise the changes of the uniformizer   *)
(*    by z0 (1 + a z0^l), a running through the roots of unity of order      *)
(*    prime to p, give infinitely many classes of p-th powers of N in        *)
(*    M* / M*^p, of which there are finitely many.                           *)
(* Before these: general lemmas (monic relations, the generic point of a     *)
(* Hopf algebra killed at its points), the complete ring of a finite         *)
(* subfield with a sharp p-th root near 1, and the tame field M in terms of  *)
(* g: its unit groups 1 + m^k as balls, the units of the top level as p-th   *)
(* powers, the effect of a change of the uniformizer on a sum of w_j z0^j.   *)
(* ========================================================================= *)
(* Pruned for this repository: 76 of the 79 theorems of this file are kept.  *)

let flat_points_ramification_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/hopf_point_lifting.ml";;
type_invention_error := false;;
needs "ANT/dvr_uniformizer_basis.ml";;
type_invention_error := false;;
needs "ANT/dvr_unit_levels.ml";;
type_invention_error := false;;
needs "FLT/padic_tame_level.ml";;
type_invention_error := true;;

let flat_points_ramification_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A set given by a property, read as two implications.                      *)
(* ------------------------------------------------------------------------- *)

let SET_EQ_GSPEC_IMP = prove
 (`!(s:A->bool) P.
        s = {x | P x} ==> (!x. x IN s ==> P x) /\ (!x. P x ==> x IN s)`,
  SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a real number between 0 and 1.                                  *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_MONO_INV_LE_EQ = prove
 (`!x m n. &0 < x /\ x < &1 ==> (x pow m <= x pow n <=> n <= m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:real`; `&m:int`; `&n:int`] REAL_ZPOW_MONO_INV_LE_EQ) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_NUM; INT_OF_NUM_LE]);;

let REAL_POW_MONO_INV_LT_EQ = prove
 (`!x m n. &0 < x /\ x < &1 ==> (x pow m < x pow n <=> n < m)`,
  SIMP_TAC[GSYM REAL_NOT_LE; GSYM NOT_LE; REAL_POW_MONO_INV_LE_EQ]);;

let REAL_POW_LEAST_LE = prove
 (`!x r. &0 < x /\ x < &1 /\ &0 < r
         ==> ?N. x pow N <= r /\ !n. x pow n <= r ==> N <= n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `\n. (x:real) pow n <= r` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`x:real`; `r:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Monic relations x^n = sum_(i<n) c_i x^i: the polynomial behind one, a     *)
(* root in an algebraically closed field, at most n roots in a domain.       *)
(* ------------------------------------------------------------------------- *)

let RING_MONIC_RELATION_POLYNOMIAL = prove
 (`!(r:A ring) n c.
        ~trivial_ring r /\ ~(n = 0) /\ (!i. i < n ==> c i IN ring_carrier r)
        ==> ?f. f IN ring_carrier(poly_ring r (:1)) /\
                poly_deg r f = n /\
                !x. x IN ring_carrier r
                    ==> poly_eval r f x =
                        ring_sub r (ring_pow r x n)
                         (ring_sum r {i | i < n}
                           (\i. ring_mul r (c i) (ring_pow r x i)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `q = ring_sum (poly_ring r (:1)) {i | i < n}
          (\i. poly_mul r (poly_const r ((c:num->A) i))
                          (poly_pow r (poly_var r one) i))` THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_polynomial r
             (poly_mul r (poly_const r ((c:num->A) i))
                         (poly_pow r (poly_var r one) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (q:(1->num)->A)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_POLYNOMIAL] THEN EXPAND_TAC "q" THEN
    REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM TRIVIAL_RING_10]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg r (q:(1->num)->A) < n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) /\ d <= n - 1 ==> d < n`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "q" THEN
    MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_POLYNOMIAL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL_LE o lhand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR; POLY_DEG_CONST; POLY_DEG_VAR_POW] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `poly_sub r (poly_pow r (poly_var r one) n) (q:(1->num)->A)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR];
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_SUB o lhand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                 POLY_DEG_VAR_POW] THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                 POLY_EVAL_POW; POLY_EVAL_VAR] THEN
    AP_TERM_TAC THEN EXPAND_TAC "q" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM RING_POLYNOMIAL] THEN
    DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR; POLY_EVAL_CONST; POLY_EVAL_POW;
                 POLY_EVAL_VAR]]);;

let ALGEBRAICALLY_CLOSED_FIELD_MONIC_RELATION_ROOT = prove
 (`!(k:A ring) n c.
        algebraically_closed_field k /\ ~(n = 0) /\
        (!i. i < n ==> c i IN ring_carrier k)
        ==> ?x. x IN ring_carrier k /\
                ring_pow k x n =
                ring_sum k {i | i < n}
                  (\i. ring_mul k (c i) (ring_pow k x i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [algebraically_closed_field]) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `c:num->A`]
    RING_MONIC_RELATION_POLYNOMIAL) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:(1->num)->A`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `poly_eval k (f:(1->num)->A) x = ring_0 k` THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_SUM]);;

let INTEGRAL_DOMAIN_MONIC_RELATION_ROOTS = prove
 (`!(r:A ring) n c.
        integral_domain r /\ ~(n = 0) /\
        (!i. i < n ==> c i IN ring_carrier r)
        ==> FINITE {x | x IN ring_carrier r /\
                        ring_pow r x n =
                        ring_sum r {i | i < n}
                          (\i. ring_mul r (c i) (ring_pow r x i))} /\
            CARD {x | x IN ring_carrier r /\
                      ring_pow r x n =
                      ring_sum r {i | i < n}
                        (\i. ring_mul r (c i) (ring_pow r x i))} <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `c:num->A`]
    RING_MONIC_RELATION_POLYNOMIAL) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`] POLY_ROOT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `poly_deg r (ring_0 (poly_ring r (:1)):(1->num)->A) = n` THEN
    ASM_REWRITE_TAC[POLY_RING; POLY_DEG_0];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC; AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* A finite free Hopf algebra over a subring of an algebraically closed      *)
(* field of characteristic 0: if every point in the field is killed by n,    *)
(* so is the generic point (multiplication by n is trivial on the algebra),  *)
(* because the points separate the algebra.                                  *)
(* ------------------------------------------------------------------------- *)

let HOPF_GENERIC_POINT_POW_EQ_ID_CHAR_0 = prove
 (`!(r:A ring) (s:B ring) (w:D ring) h u d e i b n.
        algebraically_closed_field w /\ ring_char w = 0 /\
        ring_monomorphism(r,w) u /\ hopf_algebra (r,s) h (d,e,i) /\
        finite_algebra (r,s) h /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!q. q IN hopf_points (r,s,w) (h,u)
             ==> group_pow (hopf_point_group (r,s,w) (h,u) (d,e,i)) q n =
                 group_id (hopf_point_group (r,s,w) (h,u) (d,e,i)))
        ==> group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                      (RESTRICTION (ring_carrier s) (\x. x)) n =
            group_id (hopf_point_group (r,s,s) (h,h) (d,e,i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(s,r) (e:B->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra; algebra_homomorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hopf_point_group (r,s,s) (h:A->B,h)
                    (d:B->(B#B->A)->bool,e:B->A,i:B->B)`;
                 `RESTRICTION (ring_carrier s) (\x:B. x)`; `n:num`]
    GROUP_POW) THEN
  ASM_SIMP_TAC[HOPF_POINTS_IDENTITY] THEN
  ABBREV_TAC
   `Pn = group_pow (hopf_point_group (r,s,s) (h:A->B,h)
                      (d:B->(B#B->A)->bool,e:B->A,i:B->B))
                   (RESTRICTION (ring_carrier s) (\x:B. x)) n` THEN
  REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier s:B->bool` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
  SUBGOAL_THEN
   `(Pn:B->B) x IN ring_carrier s /\ (h:A->B)((e:B->A) x) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`]
    HOPF_POINTS_SEPARATE_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_sub s ((Pn:B->B) x) ((h:A->B)((e:B->A) x))`) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `q:B->D` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[algebra_homomorphism] o
    GEN_REWRITE_RULE I [IN_HOPF_POINTS]) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SUB] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`;
                 `h:A->B`; `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `q:B->D`]
    HOPF_POINT_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`RESTRICTION (ring_carrier s) (\x:B. x)`; `n:num`]) THEN
  ASM_SIMP_TAC[HOPF_POINTS_IDENTITY] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s)
      ((q:B->D) o RESTRICTION (ring_carrier s) (\x:B. x)) = q`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(q:B->D) IN EXTENSIONAL (ring_carrier s)` THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION; o_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `y:B` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `(e:B->A) x IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB_REFL THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Elements fixed by a family of elements of a Galois group: they form a     *)
(* subfield that contains the base field, and an element of the Galois       *)
(* group that fixes a set fixes the field generated by it over the base.     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_FIXED_SUBFIELD = prove
 (`!(k:A ring) (l:B ring) h Q.
        field l /\ ring_homomorphism(k,l) h
        ==> {x | x IN ring_carrier l /\
                 !t. t IN group_carrier(galois_group(k,l) h) /\ Q t
                     ==> t x = x} subfield_of l /\
            IMAGE h (ring_carrier k) SUBSET
            {x | x IN ring_carrier l /\
                 !t. t IN group_carrier(galois_group(k,l) h) /\ Q t
                     ==> t x = x}`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`;
      `{t | t IN group_carrier(galois_group(k:A ring,l:B ring) h) /\ Q t}`]
     SUBFIELD_OF_COMMON_FIXPOINTS) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; ring_endomorphism] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; GALOIS_GROUP_FIXES]]);;

let GALOIS_GROUP_FIXES_SUBFIELD_GENERATED = prove
 (`!(k:A ring) (l:B ring) h t s x.
        field l /\ t IN group_carrier(galois_group(k,l) h) /\
        (!y. y IN s ==> t y = y) /\
        x IN ring_carrier
              (subfield_generated l (IMAGE h (ring_carrier k) UNION s))
        ==> t x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:B->B`; `\x:B. x`; `l:B ring`; `l:B ring`;
                 `IMAGE (h:A->B) (ring_carrier k) UNION s`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  ASM_SMT_TAC[GALOIS_GROUP_FIXES]);;

(* ------------------------------------------------------------------------- *)
(* A subring R of a field with an absolute value g <= 1 on R and an element  *)
(* t of R such that every nonzero element of R is t^n w with |w| = 1:        *)
(* divisibility by powers of t, and (when R is a discrete valuation ring     *)
(* with uniformizer t whose units are the elements of absolute value 1) its  *)
(* unit groups and the powers of its maximal ideal, in terms of g.           *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_SUBRING_UNIFORMIZER_DIVIDES = prove
 (`!(c:C ring) g R t k x.
        field c /\ absolute_value c g /\ R subring_of c /\
        (!x. x IN R ==> g x <= &1) /\
        t IN R /\ &0 < g t /\ g t < &1 /\
        (!x. x IN R /\ ~(x = ring_0 c)
             ==> ?n w. w IN R /\ g w = &1 /\
                       x = ring_mul c (ring_pow c t n) w) /\
        x IN R
        ==> (ring_divides (subring_generated c R) (ring_pow c t k) x <=>
             g x <= g t pow k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "le1")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fact")
       ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `R SUBSET ring_carrier(c:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:C) IN ring_carrier c /\ (x:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 c:C = ring_0 c)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow c (t:C) n IN R` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:C`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    DISCH_TAC THEN ASM_CASES_TAC `x:C = ring_0 c` THENL
     [EXISTS_TAC `ring_0 c:C` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
      ASM_MESON_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    REMOVE_THEN "fact" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `k <= n` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(g:C->real) t`; `n:num`; `k:num`]
        REAL_POW_MONO_INV_LE_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(g:C->real) x <= g t pow k` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW;
                   REAL_MUL_RID];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul c (ring_pow c t (n - k)) w:C` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; GSYM RING_POW_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let ABSOLUTE_VALUE_SUBRING_UNIFORMIZER_LEVELS = prove
 (`!(c:C ring) g R t m.
        field c /\ absolute_value c g /\ R subring_of c /\
        (!x. x IN R ==> g x <= &1) /\
        DVR(subring_generated c R) /\
        maximal_ideal (subring_generated c R) m /\
        ring_irreducible (subring_generated c R) t /\
        (!x. x IN R
             ==> (ring_unit (subring_generated c R) x <=> g x = &1)) /\
        &0 < g t /\ g t < &1 /\
        (!x. x IN R /\ ~(x = ring_0 c)
             ==> ?n w. w IN R /\ g w = &1 /\
                       x = ring_mul c (ring_pow c t n) w)
        ==> (!k x. x IN principal_units (subring_generated c R) m k <=>
                   x IN R /\ g x = &1 /\
                   g(ring_sub c x (ring_1 c)) <= g t pow k) /\
            (!k x. x IN ideal_pow (subring_generated c R) m k <=>
                   x IN R /\ g x <= g t pow k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:C) IN R` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `R:C->bool`; `t:C`]
    ABSOLUTE_VALUE_SUBRING_UNIFORMIZER_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`k:num`; `x:C`] THENL
   [MP_TAC(ISPECL [`subring_generated c (R:C->bool)`; `m:C->bool`; `t:C`;
                   `k:num`; `x:C`] PRINCIPAL_UNITS_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_CASES_TAC `(x:C) IN R` THENL
     [SUBGOAL_THEN `ring_sub c x (ring_1 c):C IN R` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_SUBRING_SUB; IN_SUBRING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    MP_TAC(ISPECL [`subring_generated c (R:C->bool)`; `m:C->bool`; `t:C`;
                   `k:num`; `x:C`] DVR_IN_IDEAL_POW_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    ASM_CASES_TAC `(x:C) IN R` THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[ring_divides] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]]]);;

(* ------------------------------------------------------------------------- *)
(* The integers of a subfield of c that is finite over Q_p, with the balls   *)
(* of g: the ball of a radius rho < 1 is the ideal of the N-th power of a    *)
(* uniformizer th, for the least N with |th|^N <= rho.                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_FINITE_SUBFIELD_BALLS = prove
 (`!p (c:C ring) h g kf Ok.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        kf subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET kf /\
        finite_extension(padic_number_field p,subfield_generated c kf) h /\
        Ok = {x | x IN kf /\ g x <= &1}
        ==> Ok subring_of c /\ integral_domain(subring_generated c Ok) /\
            ?th ee u.
                th IN Ok /\ ~(th = ring_0 c) /\ &0 < g th /\ g th < &1 /\
                ~(ee = 0) /\
                ring_unit (subring_generated c Ok) u /\ g u = &1 /\
                ring_mul c u (ring_pow c th ee) = ring_of_num c p /\
                g th pow ee = g(ring_of_num c p) /\
                adically_complete (subring_generated c Ok)
                  (ideal_generated (subring_generated c Ok) {th}) /\
                (!x. x IN Ok /\
                     (!m. x IN ideal_generated (subring_generated c Ok)
                                 {ring_pow c th m})
                     ==> x = ring_0 c) /\
                (!x m. x IN Ok
                       ==> (x IN ideal_generated (subring_generated c Ok)
                                  {ring_pow c th m} <=>
                            g x <= g th pow m)) /\
                (!x. x IN Ok /\ ~(x = ring_0 c) ==> ?n. g x = g th pow n) /\
                (!rho. &0 < rho /\ rho < &1
                       ==> ?N. g th pow N <= rho /\
                               (!n. g th pow n <= rho ==> N <= n) /\
                               (!x. x IN Ok /\ g x <= rho
                                    ==> g x <= g th pow N))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o EQT_INTRO) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `kf:C->bool`; `Ok:C->bool`]
    PADIC_FINITE_SUBFIELD_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SET_EQ_GSPEC_IMP) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "units") MP_TAC))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`th:C`; `ee:num`; `u:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ball")
       (LABEL_TAC "val"))))))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PID_IMP_INTEGRAL_DOMAIN THEN
    UNDISCH_TAC `DVR(subring_generated c (Ok:C->bool))` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `kf SUBSET ring_carrier(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(th:C) IN kf /\ th IN ring_carrier c` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real) th` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:C) IN Ok` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) u = &1 /\ u IN ring_carrier c`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) th pow ee = g(ring_of_num c p:C)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_of_num c p:C`)) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN Ok /\ ~(x = ring_0 c) ==> ?n. g x = g(th:C) pow n`
  (LABEL_TAC "valn") THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    USE_THEN "val" (MP_TAC o SPEC `x:C`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
    SUBGOAL_THEN `&0:int <= n` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(g:C->real) th`; `&0:int`; `n:int`]
        REAL_ZPOW_MONO_INV_LT_EQ) THEN
      ASM_REWRITE_TAC[REAL_ZPOW_0] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(g:C->real) x <= &1` MP_TAC THENL
       [ASM SET_TAC[]; REAL_ARITH_TAC];
      REWRITE_TAC[GSYM INT_OF_NUM_EXISTS]] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[REAL_ZPOW_NUM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`th:C`; `ee:num`; `u:C`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (g:C->real) x` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(g:C->real) th`; `(g:C->real) x`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM; REAL_NOT_LT] THEN
    X_GEN_TAC `m:num` THEN
    REMOVE_THEN "ball" (MP_TAC o SPECL [`x:C`; `m:num`]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `rho:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(g:C->real) th`; `rho:real`] REAL_POW_LEAST_LE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:C = ring_0 c` THENL
     [ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_POW_LE; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REMOVE_THEN "valn" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_MONO_INV_LE_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* A sharp p-th root near one: for |x - 1| < |p|^(p/(p-1)) the p-th root of  *)
(* x close to 1 exists in Q_p(x).                                            *)
(* ------------------------------------------------------------------------- *)

let PADIC_PTH_ROOT_NEAR_ONE_SHARP = prove
 (`!p (c:C ring) h g x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        x IN ring_carrier c /\
        g(ring_sub c x (ring_1 c)) pow (p - 1) < g(ring_of_num c p) pow p
        ==> ?y. y IN ring_carrier
                      (subfield_generated c
                        (IMAGE h (ring_carrier(padic_number_field p)) UNION
                         {x})) /\
                ring_pow c y p = x /\
                g(ring_of_num c p) * g(ring_sub c y (ring_1 c)) <=
                g(ring_sub c x (ring_1 c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `kf = ring_carrier
          (subfield_generated c
            (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                   (ring_carrier(padic_number_field p)) UNION {x:C}))` THEN
  SUBGOAL_THEN `kf subfield_of (c:C ring)` ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_carrier(padic_number_field p)) SUBSET kf /\ (x:C) IN kf`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_SING] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field p,subfield_generated c kf)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC PADIC_FINITE_SUBSET_FINITE_EXTENSION THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `kf SUBSET ring_carrier(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `d:C = ring_sub c x (ring_1 c)` THEN
  SUBGOAL_THEN `ring_of_num c p IN kf /\ (d:C) IN kf /\ ring_1 c IN kf`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    ASM_SMT_TAC[IN_SUBFIELD_SUB; IN_SUBFIELD_1; SUBFIELD_IMP_SUBRING_OF;
                  IN_SUBRING_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `d:C = ring_0 c` THENL
   [EXISTS_TAC `ring_1 c:C` THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_SUB_REFL; RING_1; ABSOLUTE_VALUE_0] THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    UNDISCH_TAC `d:C = ring_0 c` THEN EXPAND_TAC "d" THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `z:C = ring_div c d (ring_of_num c p)` THEN
  SUBGOAL_THEN `(z:C) IN kf /\ z IN ring_carrier c` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[ring_div] THEN
    ASM_SMT_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_of_num c p) * g(z:C) = g(d:C) /\
    &0 < g z /\ g z < &1 /\ g z pow (p - 1) < g(ring_of_num c p:C)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < (g:C->real) d` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real) z = g d / g(ring_of_num c p:C)`
    SUBST1_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; RING_OF_NUM];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT
     `a /\ b /\ d /\ (b /\ d ==> c) ==> a /\ b /\ c /\ d`) THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_LT_DIV] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_DIV] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_POW_LT] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      SIMP_TAC[ARITH_RULE `2 <= p ==> SUC(p - 1) = p`] THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN
      DISCH_THEN(MP_TAC o SPEC `p - 1` o MATCH_MP REAL_POW_LE_1) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `kf:C->bool`;
                 `{x:C | x IN kf /\ g x <= &1}`]
    PADIC_FINITE_SUBFIELD_BALLS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Ok = {x:C | x IN kf /\ g x <= &1}` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SET_EQ_GSPEC_IMP o SYM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`th:C`; `ee:num`; `u:C`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(g:C->real) z` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:real`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ee < (p - 1) * N` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(g:C->real) th`; `N * (p - 1)`; `ee:num`]
      REAL_POW_MONO_INV_LT_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [MULT_SYM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `(g:C->real) th pow ee`)) THEN
    TRANS_TAC REAL_LET_TRANS `(g:C->real) z pow (p - 1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:C) IN ideal_generated (subring_generated c Ok) {ring_pow c th N}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(z:C) IN Ok` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (Ok:C->bool)`; `th:C`; `p:num`;
                 `u:C`; `ee:num`; `N:num`; `z:C`] RING_PTH_ROOT_NEAR_ONE) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_POW_SUBRING_GENERATED;
               RING_OF_NUM_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED;
               REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(?!y:C. Q y) ==> ?y. Q y`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y0:C) IN Ok` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (Ok:C->bool)`;
                   `{ring_pow c (th:C) N}`] IDEAL_GENERATED_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y0:C) IN kf /\ y0 IN ring_carrier c` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_add c (ring_1 c) y0:C` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_SUBFIELD_ADD];
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "z" THEN REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`c:C ring`; `ring_of_num c p:C`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    SUBGOAL_THEN `ring_inv c (ring_of_num c p:C) IN ring_carrier c`
    MP_TAC THENL [SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
    EXPAND_TAC "d" THEN
    UNDISCH_TAC `(x:C) IN ring_carrier c` THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`] RING_OF_NUM) THEN
    SPEC_TAC(`ring_inv c (ring_of_num c p:C)`,`i:C`) THEN
    SPEC_TAC(`ring_of_num c p:C`,`P:C`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    SUBGOAL_THEN
     `ring_sub c (ring_add c (ring_1 c) y0) (ring_1 c):C = y0`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(y0:C) IN ring_carrier c` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(g:C->real) d`)) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS `(g:C->real) th pow N` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integers Om of the tame field (z0^e = p, e prime to p) as a discrete  *)
(* valuation ring in terms of g: its maximal ideal m, (p) = m^e, the unit    *)
(* groups 1 + m^k and the powers m^k as balls.                               *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_INTEGERS_LEVELS = prove
 (`!p (c:C ring) h g e z0 Om.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        Om = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x}
        ==> Om subring_of c /\ z0 IN Om /\ &0 < g z0 /\ g z0 < &1 /\
            g z0 pow e = g(ring_of_num c p) /\
            DVR(subring_generated c Om) /\
            ring_irreducible (subring_generated c Om) z0 /\
            (!x. x IN Om /\ ~(x = ring_0 c) ==> ?n. g x = g z0 pow n) /\
            (!x. ring_unit (subring_generated c Om) x <=>
                 x IN Om /\ g x = &1) /\
            ?m. maximal_ideal (subring_generated c Om) m /\
                ideal_generated (subring_generated c Om) {ring_of_num c p} =
                ideal_pow (subring_generated c Om) m e /\
                (!x. x IN m <=> x IN Om /\ g x < &1) /\
                (!k x. x IN principal_units (subring_generated c Om) m k <=>
                       x IN Om /\ g x = &1 /\
                       g(ring_sub c x (ring_1 c)) <= g z0 pow k) /\
                (!k x. x IN ideal_pow (subring_generated c Om) m k <=>
                       x IN Om /\ g x <= g z0 pow k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`;
                 `{x | x IN ring_carrier c /\ g x <= &1 /\
                       !t. t IN group_carrier
                             (galois_group(padic_number_field p,c)
                               (h:((num->int->bool)#(num->int->bool)->bool)
                                  ->C)) /\
                           (!y. y IN ring_carrier c /\ g y <= &1
                                ==> g(ring_sub c (t y) y) < &1)
                           ==> t x = (x:C)}`;
                 `Om:C->bool`] PADIC_TAME_INTEGERS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SET_EQ_GSPEC_IMP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "units")
     (CONJUNCTS_THEN2 (LABEL_TAC "fact") (K ALL_TAC)))))))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `Om SUBSET ring_carrier(c:C ring)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN Om /\ ~(x = ring_0 c) ==> ?n. g x = g(z0:C) pow n`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    USE_THEN "fact" (MP_TAC o SPEC `x:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `n:num` THEN
    SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW;
                 REAL_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN ASM_CASES_TAC `(x:C) IN Om` THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  EXISTS_TAC `ideal_generated (subring_generated c Om) {z0:C}` THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`; `z0:C`]
      RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `DVR(subring_generated c (Om:C->bool))` THEN
      SIMP_TAC[DVR];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`;
                   `ideal_generated (subring_generated c Om) {z0:C}`;
                   `z0:C`; `ring_1 c:C`; `e:num`; `ring_of_num c p:C`]
      DVR_IDEAL_GENERATED_UNIFORMIZER_POW) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED;
                    CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_OF_NUM] THEN
    MP_TAC(ISPEC `subring_generated c (Om:C->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `Om:C->bool`; `z0:C`;
                 `ideal_generated (subring_generated c Om) {z0:C}`]
    ABSOLUTE_VALUE_SUBRING_UNIFORMIZER_LEVELS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th] THEN MP_TAC(SPEC `1` (CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `ideal_pow (subring_generated c Om)
      (ideal_generated (subring_generated c Om) {z0:C}) 1 =
    ideal_generated (subring_generated c Om) {z0}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IDEAL_POW_1 THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN X_GEN_TAC `x:C` THEN
  REWRITE_TAC[REAL_POW_1] THEN
  ASM_CASES_TAC `(x:C) IN Om` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `x:C = ring_0 c` THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REMOVE_THEN "val" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`(g:C->real) z0`; `n:num`; `1`]
    REAL_POW_MONO_INV_LE_EQ) THEN
  ASM_REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `(g:C->real) z0 pow 0 < &1` THEN
  REWRITE_TAC[real_pow; REAL_LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The tame field M (the elements fixed by the inertia elements that fix     *)
(* z0, z0^e = p, e prime to p) with its integers Om, in terms of g: M is a   *)
(* subfield over Q_p with value group |z0|^Z; Om is a discrete valuation     *)
(* ring with uniformizer z0, maximal ideal m, (p) = m^e; the unit groups     *)
(* 1 + m^k and the powers m^k are balls of M.                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_FIELD_LEVELS = prove
 (`!p (c:C ring) h g e z0 Mf Om.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        Mf = {x | x IN ring_carrier c /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x} /\
        Om = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x}
        ==> Mf subfield_of c /\
            IMAGE h (ring_carrier(padic_number_field p)) SUBSET Mf /\
            z0 IN Mf /\
            (!x. x IN Om <=> x IN Mf /\ g x <= &1) /\
            Om subring_of c /\ &0 < g z0 /\ g z0 < &1 /\
            g z0 pow e = g(ring_of_num c p) /\
            DVR(subring_generated c Om) /\
            ring_irreducible (subring_generated c Om) z0 /\
            (!x. x IN Mf /\ ~(x = ring_0 c) ==> ?n:int. g x = g z0 zpow n) /\
            (!x. ring_unit (subring_generated c Om) x <=>
                 x IN Mf /\ g x = &1) /\
            ?m. maximal_ideal (subring_generated c Om) m /\
                ideal_generated (subring_generated c Om) {ring_of_num c p} =
                ideal_pow (subring_generated c Om) m e /\
                (!x. x IN m <=> x IN Mf /\ g x < &1) /\
                (!k x. x IN principal_units (subring_generated c Om) m k <=>
                       x IN Mf /\ g x = &1 /\
                       g(ring_sub c x (ring_1 c)) <= g z0 pow k) /\
                (!k x. x IN ideal_pow (subring_generated c Om) m k <=>
                       x IN Mf /\ g x <= g z0 pow k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "vg" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `Om:C->bool`]
    PADIC_TAME_INTEGERS_LEVELS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `\t:C->C. (!y. y IN ring_carrier c /\ g y <= &1
                   ==> (g:C->real)(ring_sub c (t y) y) < &1) /\
              t z0 = (z0:C)`] GALOIS_FIXED_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `m:C->bool` STRIP_ASSUME_TAC)))))))))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!k. (g:C->real) z0 pow k <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN CONV_TAC TAUT;
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    USE_THEN "vg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT
     `(p ==> q) ==> ((a /\ q /\ f) /\ p <=> (a /\ f) /\ p)`) THEN
    REAL_ARITH_TAC;
    EXISTS_TAC `m:C->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT
     `(p ==> q) ==> ((a /\ q /\ f) /\ p <=> (a /\ f) /\ p)`) THENL
     [REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `(g:C->real) z0 pow k` THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* An element at distance less than 1 from 1 has absolute value 1.           *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_NEAR_ONE = prove
 (`!(k:A ring) f x.
        nonarchimedean_absolute_value k f /\ ~(ring_1 k = ring_0 k) /\
        x IN ring_carrier k /\ f(ring_sub k x (ring_1 k)) < &1
        ==> f x = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_1 k:A`;
                 `ring_sub k (ring_1 k) x:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_STRICT) THEN
  ASM_SIMP_TAC[RING_1; RING_SUB; ABSOLUTE_VALUE_1] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_1 k) (ring_sub k (ring_1 k) x):A = x`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(f:A->real)(ring_sub k (ring_1 k) x) = f(ring_sub k x (ring_1 k))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_SUB THEN ASM_REWRITE_TAC[RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The representatives of the residue field (0 and the roots of unity of     *)
(* order prime to p) lie in the unit ball and are fixed by the inertia.      *)
(* ------------------------------------------------------------------------- *)

let PADIC_REPRESENTATIVES_INERTIA_FIXED = prove
 (`!p (c:C ring) h g z.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        z IN ring_carrier c /\
        (z = ring_0 c \/ ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c)
        ==> g z <= &1 /\ (~(z = ring_0 c) ==> g z = &1) /\
            !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1)
                ==> t z = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) STRIP_ASSUME_TAC))))) THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_POS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z = &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(g:C->real) z`; `n:num`] REAL_POW_EQ_1_IMP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
        FIRST_X_ASSUM(MP_TAC o AP_TERM `g:C->real`) THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_1]];
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z:C`] ABSOLUTE_VALUE_POS) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `t:C->C`]
    PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The units of the top level of the tame field are p-th powers: for         *)
(* z0^((p-1) e1) = p an element x of M with |x - 1| <= |z0|^(p e1) is the    *)
(* p-th power of an element y of M with |y - 1| <= |z0|^e1. (One step by an  *)
(* Artin-Schreier equation in the residue field, then a p-th root near 1 in  *)
(* the complete ring of a finite subfield.)                                  *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_TOP_UNITS_PTH_POWERS = prove
 (`!p (c:C ring) h g e1 z0 x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e1) /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        x IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t x = x) /\
        g(ring_sub c x (ring_1 c)) <= g z0 pow (p * e1)
        ==> ?y. y IN ring_carrier c /\
                (!t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1) /\
                     t z0 = z0
                     ==> t y = y) /\
                ring_pow c y p = x /\
                g(ring_sub c y (ring_1 c)) <= g z0 pow e1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o EQT_INTRO)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "xfix" o EQT_INTRO)
      ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(e1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow c (z0:C) ((p - 1) * 0) = ring_of_num c p` THEN
    REWRITE_TAC[MULT_CLAUSES; RING_POW_0] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides (p - 1) * e1)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p - 1`; `e1:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_UNIT_BALL_RESIDUE_ARTIN_SCHREIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "as" o EQT_INTRO) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_REPRESENTATIVES_INERTIA_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep" o EQT_INTRO) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_PTH_ROOT_NEAR_ONE_SHARP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "root" o EQT_INTRO) THEN
  ABBREV_TAC
   `Mf = {x | x IN ring_carrier c /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c)
                          (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> (g:C->real)(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t x = (x:C)}` THEN
  ABBREV_TAC
   `Om = {x | x IN ring_carrier c /\ g x <= &1 /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c)
                          (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> (g:C->real)(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t x = (x:C)}` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`; `Mf:C->bool`;
                 `Om:C->bool`] PADIC_TAME_FIELD_LEVELS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:C) IN Mf /\
    (!z:C. z IN ring_carrier c /\
           (z = ring_0 c \/ ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c)
           ==> z IN Mf /\ g z <= &1) /\
    (!y:C. y IN Mf
          ==> !t. t IN group_carrier
                        (galois_group(padic_number_field p,c)
                          (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> (g:C->real)(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t y = y)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fixed" o EQT_INTRO))) THENL
   [EXPAND_TAC "Mf" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `z:C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    (fst(dest_var(rand(concl th))) = "Om" ||
     fst(dest_var(rand(concl th))) = "Mf")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gp")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `m:C->bool` STRIP_ASSUME_TAC))))))))))))) THEN
  SUBGOAL_THEN `!y:C. y IN Mf ==> y IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z0 pow (p * e1) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_1_LT THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; MULT_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) x = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_NEAR_ONE THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`; `m:C->bool`; `p:num`;
                 `e1:num`; `z0:C`; `ring_1 c:C`; `x:C`]
    PRINCIPAL_UNITS_PRIME_ROOT_MID) THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (Om:C->bool)) = Om`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBFIELD_1];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_1];
      SIMP_TAC[RING_MUL_LID; RING_OF_NUM];
      ALL_TAC] THEN
    X_GEN_TAC `a:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "as" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(b:C) IN Mf /\ g b <= &1` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul c (ring_1 c) b:C = b` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_LID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[IN_SUBFIELD_ADD; IN_SUBFIELD_SUB; IN_SUBFIELD_POW];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:C` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `q:C = ring_pow c x1 p` THEN
  ABBREV_TAC `i:C = ring_inv c q` THEN
  SUBGOAL_THEN
   `(x1:C) IN ring_carrier c /\ (x:C) IN ring_carrier c /\
    (q:C) IN Mf /\ q IN ring_carrier c /\ (g:C->real) q = &1 /\
    (i:C) IN Mf /\ i IN ring_carrier c /\ g i = &1 /\
    ring_mul c q i = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(x1:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:C) IN Mf /\ q IN ring_carrier c` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN ASM_MESON_TAC[IN_SUBFIELD_POW; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real) q = &1` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; REAL_POW_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q:C = ring_0 c)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(g:C->real)(ring_0 c) = &1` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "i" THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV; ABSOLUTE_VALUE_INV;
                 REAL_INV_1] THEN
    ASM_MESON_TAC[IN_SUBFIELD_INV];
    ALL_TAC] THEN
  ABBREV_TAC `v:C = ring_mul c x i` THEN
  SUBGOAL_THEN
   `(v:C) IN Mf /\ v IN ring_carrier c /\ ring_mul c q v = x /\
    (g:C->real)(ring_sub c v (ring_1 c)) <= g(z0:C) pow (p * e1 + 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBFIELD_MUL];
      ASM_SIMP_TAC[RING_MUL];
      MAP_EVERY UNDISCH_TAC
       [`ring_mul c q i:C = ring_1 c`; `(i:C) IN ring_carrier c`;
        `(q:C) IN ring_carrier c`; `(x:C) IN ring_carrier c`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      SUBGOAL_THEN
       `ring_sub c (ring_mul c x i) (ring_1 c):C =
        ring_mul c (ring_sub c x q) i`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`ring_mul c q i:C = ring_1 c`; `(i:C) IN ring_carrier c`;
          `(q:C) IN ring_carrier c`; `(x:C) IN ring_carrier c`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; REAL_MUL_RID] THEN
      SUBGOAL_THEN `(g:C->real)(ring_sub c x q) = g(ring_sub c q x)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_SUB THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REMOVE_THEN "root" (MP_TAC o SPEC `v:C` o EQT_ELIM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [TRANS_TAC REAL_LET_TRANS
     `((g:C->real) z0 pow (p * e1 + 1)) pow (p - 1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
      ASM_SIMP_TAC[RING_SUB; RING_1];
      ALL_TAC] THEN
    USE_THEN "gp" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_POW_POW] THEN
    MP_TAC(ISPECL [`(g:C->real) z0`; `(p * e1 + 1) * (p - 1)`;
                   `((p - 1) * e1) * p`] REAL_POW_MONO_INV_LT_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
    MATCH_MP_TAC(ARITH_RULE `a = b /\ 0 < c ==> a < b + c`) THEN
    CONJ_TAC THENL [REWRITE_TAC[MULT_AC]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y2:C) IN Mf` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`c:C ring`; `Mf:C->bool`;
      `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
             (ring_carrier(padic_number_field p)) UNION {v:C}`]
     SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y2:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul c x1 y2:C` THEN
  SUBGOAL_THEN `ring_mul c x1 y2:C IN Mf` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBFIELD_MUL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    USE_THEN "fixed" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c (ring_mul c x1 y2) (ring_1 c):C =
    ring_add c (ring_mul c x1 (ring_sub c y2 (ring_1 c)))
               (ring_sub c x1 (ring_1 c))`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(y2:C) IN ring_carrier c`; `(x1:C) IN ring_carrier c`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                 `ring_mul c x1 (ring_sub c y2 (ring_1 c)):C`;
                 `ring_sub c x1 (ring_1 c):C`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; ABSOLUTE_VALUE_MUL;
               REAL_MUL_LID] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= e /\ b <= e ==> x <= max a b ==> x <= e`) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `(g:C->real) z0 pow (e1 + 1)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(g:C->real)(ring_sub c y2 (ring_1 c))`;
                   `(g:C->real) z0 pow (e1 + 1)`;
                   `(g:C->real)(ring_of_num c p)`] REAL_LE_LMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC REAL_LE_TRANS `(g:C->real)(ring_sub c v (ring_1 c))` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(g:C->real) z0 pow (p * e1 + 1)` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gp" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_POW_ADD] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
     (LAND_CONV o LAND_CONV o LAND_CONV)
     [MATCH_MP (ARITH_RULE `2 <= p ==> p = (p - 1) + 1`) th]) THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* (1 + x)^n is as close to 1 as x is small (|x| <= 1).                      *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_ONE_ADD_POW_SUB_ONE = prove
 (`!(k:A ring) f x n.
        nonarchimedean_absolute_value k f /\ ~(ring_1 k = ring_0 k) /\
        x IN ring_carrier k /\ f x <= &1
        ==> f(ring_sub k (ring_pow k (ring_add k (ring_1 k) x) n)
                         (ring_1 k)) <= f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `&0 <= (f:A->real) x` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  ABBREV_TAC `u:A = ring_add k (ring_1 k) x` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (f:A->real) u <= &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_ADD; RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_1 k:A`; `x:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_SIMP_TAC[RING_1; ABSOLUTE_VALUE_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  ABBREV_TAC `v:A = ring_pow k u n` THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k u v) (ring_1 k):A =
    ring_add k (ring_mul k u (ring_sub k v (ring_1 k))) x`
  SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN
    MAP_EVERY UNDISCH_TAC
     [`(v:A) IN ring_carrier k`; `(x:A) IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`;
                 `ring_mul k u (ring_sub k v (ring_1 k)):A`; `x:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; ABSOLUTE_VALUE_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= e ==> y <= max a e ==> y <= e`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_SUB; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The change of the uniformizer z0 |-> z0 (1 + eta) in a sum of w_j z0^j    *)
(* with inertia-fixed coefficients: the sum moves by at most |eta| times     *)
(* itself.                                                                   *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_TWIST_NEAR = prove
 (`!p (c:C ring) h g k z0 et Ou w.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        et IN ring_carrier c /\ g et <= &1 /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        (!j. j < k ==> w j IN Ou)
        ==> g(ring_sub c
               (ring_sum c {j | j < k}
                 (\j. ring_mul c (w j)
                       (ring_pow c
                         (ring_mul c z0 (ring_add c (ring_1 c) et)) j)))
               (ring_sum c {j | j < k}
                 (\j. ring_mul c (w j) (ring_pow c z0 j)))) <=
            g et *
            g(ring_sum c {j | j < k}
               (\j. ring_mul c (w j) (ring_pow c z0 j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o EQT_INTRO) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `k:num`; `z0:C`; `Ou:C->bool`;
    `{x | x IN ring_carrier c /\ g x <= &1 /\
          !t. t IN group_carrier
                (galois_group(padic_number_field p,c)
                  (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1) /\
              t z0 = z0
              ==> t x = (x:C)}`] PADIC_TAME_INTEGERS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`w:num->C`] o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bound") THEN
  SUBGOAL_THEN `!x:C. x IN Ou ==> x IN ring_carrier c /\ g x <= &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "Ou")) THEN
  SUBGOAL_THEN `!j. j < k ==> (w:num->C) j IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u:C = ring_add c (ring_1 c) et` THEN
  SUBGOAL_THEN `(u:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
  ABBREV_TAC
   `sw:C = ring_sum c {j | j < k}
            (\j. ring_mul c (w j) (ring_pow c z0 j))` THEN
  SUBGOAL_THEN
   `ring_sub c
     (ring_sum c {j | j < k}
       (\j. ring_mul c (w j) (ring_pow c (ring_mul c z0 u) j)))
     (ring_sum c {j | j < k} (\j. ring_mul c (w j) (ring_pow c z0 j))):C =
    ring_sum c {j | j < k}
     (\j. ring_mul c (ring_mul c (w j) (ring_pow c z0 j))
                     (ring_sub c (ring_pow c u j) (ring_1 c)))`
  MP_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    SUBGOAL_THEN
     `(w:num->C) j IN ring_carrier c /\ ring_pow c z0 j IN ring_carrier c /\
      ring_pow c (u:C) j IN ring_carrier c`
    MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SPEC_TAC(`ring_pow c (u:C) j`,`b:C`) THEN
    SPEC_TAC(`ring_pow c (z0:C) j`,`a:C`) THEN
    SPEC_TAC(`(w:num->C) j`,`d:C`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "sw" THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_1; ABSOLUTE_VALUE_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
    ASM_SIMP_TAC[RING_POW];
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(w:num->C) j`;
                   `ring_pow c (z0:C) j`] ABSOLUTE_VALUE_MUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "bound" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1];
    EXPAND_TAC "u" THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ONE_ADD_POW_SUB_ONE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A sum in a subring, all of whose terms lie in the subring.                *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_SUBRING_GENERATED_EQ = prove
 (`!(r:A ring) s (k:K->bool) f.
        s subring_of r /\ (!x. x IN k ==> f x IN s)
        ==> ring_sum (subring_generated r s) k f = ring_sum r k f`,
  SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN REPEAT STRIP_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two changes of the uniformizer, z0 |-> z0 (1 + a z0^l) and the same with  *)
(* b, where a and b are inertia-fixed and incongruent: the two sums differ   *)
(* by exactly |z0|^(i0 + l), where w_i0 is the first unit coefficient after  *)
(* the constant one and i0 < k is prime to p.                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_TWIST_DIFFERENCE = prove
 (`!p (c:C ring) h g k z0 Ou w i0 l a b.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        (!j. j < k ==> w j IN Ou) /\
        i0 < k /\ ~(p divides i0) /\ ~(l = 0) /\
        g(w i0) = &1 /\ (!j. 0 < j /\ j < i0 ==> g(w j) < &1) /\
        a IN Ou /\ b IN Ou /\ g(ring_sub c a b) = &1
        ==> g(ring_sub c
               (ring_sum c {j | j < k}
                 (\j. ring_mul c (w j)
                       (ring_pow c
                         (ring_mul c z0
                           (ring_add c (ring_1 c)
                             (ring_mul c a (ring_pow c z0 l)))) j)))
               (ring_sum c {j | j < k}
                 (\j. ring_mul c (w j)
                       (ring_pow c
                         (ring_mul c z0
                           (ring_add c (ring_1 c)
                             (ring_mul c b (ring_pow c z0 l)))) j)))) =
            g z0 pow (i0 + l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o EQT_INTRO) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pu" o EQT_INTRO) THEN
  ABBREV_TAC
   `Mf = {x | x IN ring_carrier c /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c)
                          (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> (g:C->real)(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t x = (x:C)}` THEN
  ABBREV_TAC
   `Om = {x | x IN ring_carrier c /\ g x <= &1 /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c)
                          (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> (g:C->real)(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t x = (x:C)}` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `Mf:C->bool`;
                 `Om:C->bool`] PADIC_TAME_FIELD_LEVELS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C. x IN Ou ==> x IN Mf /\ g x <= &1 /\ x IN ring_carrier c) /\
    (!x:C. x IN Ou /\ ~(x = ring_0 c)
           ==> ?n w. w IN ring_carrier c /\ g w = &1 /\
                     ring_mul c (ring_pow c (ring_of_num c p) n) w = x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "Mf" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[];
      X_GEN_TAC `x:C` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "pu" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    (is_var(rand(concl th)) &&
     (fst(dest_var(rand(concl th))) = "Om" ||
      fst(dest_var(rand(concl th))) = "Mf") ||
     is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "Ou")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `m:C->bool` STRIP_ASSUME_TAC))))))))))))) THEN
  SUBGOAL_THEN `!y:C. y IN Mf ==> y IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num c p IN Mf /\ (g:C->real)(ring_of_num c p) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_SMT_TAC[IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (Om:C->bool)) = Om`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN Ou /\ g x < &1
          ==> ring_divides (subring_generated c Om) (ring_of_num c p) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:C) IN Mf /\ g x <= &1 /\ x IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_divides; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_CASES_TAC `x:C = ring_0 c` THENL
     [EXISTS_TAC `ring_0 c:C` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; ABSOLUTE_VALUE_0;
                   REAL_POS] THEN
      ASM_SMT_TAC[IN_SUBFIELD_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real) x <= g(ring_of_num c p)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:C` o check (fun th ->
        is_forall(concl th) &&
        is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `x':C`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (SUBST_ALL_TAC o SYM))))) THEN
      UNDISCH_TAC
       `(g:C->real)(ring_mul c (ring_pow c (ring_of_num c p) n) x') < &1` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW;
                   RING_OF_NUM; REAL_MUL_RID] THEN
      ASM_CASES_TAC `n = 0` THEN
      ASM_REWRITE_TAC[real_pow; REAL_LT_REFL] THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_div c x (ring_of_num c p):C` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      ASM_MESON_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; RING_OF_NUM; REAL_LE_LDIV_EQ;
                   REAL_MUL_LID];
      REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`c:C ring`; `ring_of_num c p:C`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN
      SUBGOAL_THEN `ring_inv c (ring_of_num c p:C) IN ring_carrier c`
      MP_TAC THENL [SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
      UNDISCH_TAC `(x:C) IN ring_carrier c` THEN
      MP_TAC(ISPECL [`c:C ring`; `p:num`] RING_OF_NUM) THEN
      SPEC_TAC(`ring_inv c (ring_of_num c p:C)`,`i:C`) THEN
      SPEC_TAC(`ring_of_num c p:C`,`P:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:C. d IN Ou
          ==> ring_sum (subring_generated c Om) {i | i < k}
               (\i. ring_mul c (w i)
                     (ring_pow c
                       (ring_mul c z0
                         (ring_add c (ring_1 c)
                           (ring_mul c d (ring_pow c z0 l)))) i)) =
              ring_sum c {i | i < k}
               (\i. ring_mul c (w i)
                     (ring_pow c
                       (ring_mul c z0
                         (ring_add c (ring_1 c)
                           (ring_mul c d (ring_pow c z0 l)))) i))`
  (fun th -> MP_TAC(CONJ (MATCH_MP th (ASSUME `(a:C) IN Ou`))
                         (MATCH_MP th (ASSUME `(b:C) IN Ou`)))) THENL
   [X_GEN_TAC `d:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_EQ THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:C) IN Om /\ (w:num->C) j IN Om /\ (z0:C) IN Om`
    MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    UNDISCH_TAC `Om subring_of (c:C ring)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MESON_TAC[IN_SUBRING_MUL; IN_SUBRING_ADD; IN_SUBRING_POW; IN_SUBRING_1];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sa") (LABEL_TAC "sb"))] THEN
  MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`; `m:C->bool`; `z0:C`;
                 `p:num`; `k:num`; `k:num`; `i0:num`; `l:num`; `w:num->C`;
                 `a:C`; `b:C`] DVR_POWER_SUM_TWIST_DIFFERENCE) THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBFIELD_SUB THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:C`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(v:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW;
               REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The integers OE of a subfield E of a field with a nonarchimedean absolute *)
(* value, and the ball JE of a radius rho <= 1 in E: OE is a subring, JE an  *)
(* ideal of it, and two elements of OE have the same class modulo JE iff     *)
(* their distance is at most rho.                                            *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_BALL_QUOTIENT = prove
 (`!(c:C ring) g ke rho OE JE.
        field c /\ nonarchimedean_absolute_value c g /\
        ke subfield_of c /\ &0 < rho /\ rho <= &1 /\
        OE = {x | x IN ke /\ g x <= &1} /\ JE = {x | x IN ke /\ g x <= rho}
        ==> OE subring_of c /\
            ring_ideal (subring_generated c OE) JE /\
            (!x y. x IN OE /\ y IN OE
                   ==> (ring_coset (subring_generated c OE) JE x =
                        ring_coset (subring_generated c OE) JE y <=>
                        g(ring_sub c x y) <= rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `(!x:C. x IN OE <=> x IN ke /\ g x <= &1) /\
    (!x:C. x IN JE <=> x IN ke /\ g x <= rho)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:C->bool`))) THEN
  SUBGOAL_THEN `~(ring_1 c:C = ring_0 c)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN ke ==> x IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN ke /\ y IN ke
            ==> g(ring_add c x y) <= max (g x) (g y) /\
                g(ring_mul c x y) = g x * g y /\
                g(ring_neg c x) = g x /\ &0 <= g x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_NEG] THEN
    ASM_MESON_TAC[ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 c IN ke /\ ring_1 c IN ke /\
    (!x:C. x IN ke ==> ring_neg c x IN ke) /\
    (!x y:C. x IN ke /\ y IN ke ==> ring_add c x y IN ke) /\
    (!x y:C. x IN ke /\ y IN ke ==> ring_sub c x y IN ke) /\
    (!x y:C. x IN ke /\ y IN ke ==> ring_mul c x y IN ke)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBFIELD_0; IN_SUBFIELD_1; IN_SUBFIELD_NEG;
                  IN_SUBFIELD_ADD; IN_SUBFIELD_SUB; IN_SUBFIELD_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN ke /\ y IN ke /\ g x <= &1 /\ g y <= rho
            ==> g(ring_mul c x y) <= rho`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN ke /\ y IN ke /\ (g:C->real) x <= rho /\ g y <= rho
            ==> g(ring_add c x y) <= rho`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:C`; `y:C`] o check (fun th ->
      is_forall(concl th) && free_in `max:real->real->real` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_1; REAL_POS;
                 REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:C`; `y:C`] o check (fun th ->
        is_forall(concl th) &&
        free_in `max:real->real->real` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (OE:C->bool)) = OE`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_ideal; CONJUNCT2 SUBRING_GENERATED; SUBSET] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_IMP_LE] THEN
    ASM_MESON_TAC[REAL_LE_TRANS];
    DISCH_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`; `JE:C->bool`;
                 `x:C`; `y:C`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `!x:C. x IN OE <=> x IN ke /\ g x <= &1`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image of Z_p in c lies in the unit ball and in the image of Q_p.      *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGERS_UNIT_BALL = prove
 (`!p (c:C ring) h g a.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        a IN ring_carrier(padic_integer_ring p)
        ==> (h o padic_integer_inclusion p) a IN ring_carrier c /\
            g((h o padic_integer_inclusion p) a) <= &1 /\
            (h o padic_integer_inclusion p) a IN
            IMAGE h (ring_carrier(padic_number_field p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO) ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,padic_number_field p)
      (padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ c /\ (a ==> b) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[o_THM] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_TAC THEN
    USE_THEN "ball" (MP_TAC o SPEC
     `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) a` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A finite flat Hopf algebra over Z_p and its points in c: Z_p lies in the  *)
(* unit ball, the algebra has a finite basis, its points in c are finitely   *)
(* many and have their values in the unit ball.                              *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_SETTING = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs
        ==> ring_homomorphism(padic_integer_ring p,s) hs /\
            ring_monomorphism(padic_integer_ring p,c)
              (h o padic_integer_inclusion p) /\
            (!a. a IN ring_carrier(padic_integer_ring p)
                 ==> (h o padic_integer_inclusion p) a IN ring_carrier c /\
                     g((h o padic_integer_inclusion p) a) <= &1 /\
                     (h o padic_integer_inclusion p) a IN
                     IMAGE h (ring_carrier(padic_number_field p))) /\
            FINITE(hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)) /\
            (!q x. q IN hopf_points (padic_integer_ring p,s,c)
                         (hs,h o padic_integer_inclusion p) /\
                   x IN ring_carrier s
                   ==> q x IN ring_carrier c /\ g(q x) <= &1) /\
            ?b. FINITE b /\ b SUBSET ring_carrier s /\
                module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s) hs) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,padic_number_field p)
      (padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. integral_element (padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) x
          ==> x IN ring_carrier c /\ g x <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ball" (MP_TAC o SPEC `x:C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[o_THM] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`] FINITE_FLAT_ALGEBRA_PID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `DVR(padic_integer_ring p)` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`; `b:B->bool`]
    HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:B->C`; `x:B`] THEN
    REWRITE_TAC[IN_HOPF_POINTS] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `hs:(num->int->bool)->B`] THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET o
      REWRITE_RULE[algebra_module]) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism tw from the integers OL of a finite subfield of c    *)
(* into the integers OE of a subfield E over Q_p modulo the ball JE of a     *)
(* radius rho < |p|: it keeps absolute values above rho (a lift of tw y has *)
(* the absolute value of y, or both are at most rho), and it is the class    *)
(* map on Z_p.                                                               *)
(* ------------------------------------------------------------------------- *)

let PADIC_BALL_QUOTIENT_HOMOMORPHISM = prove
 (`!p (c:C ring) h g kf OL ke rho OE JE tw.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        kf subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET kf /\
        finite_extension(padic_number_field p,subfield_generated c kf) h /\
        OL = {x | x IN kf /\ g x <= &1} /\
        ke subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET ke /\
        &0 < rho /\ rho < g(ring_of_num c p) /\
        OE = {x | x IN ke /\ g x <= &1} /\ JE = {x | x IN ke /\ g x <= rho} /\
        ring_homomorphism
         (subring_generated c OL,
          quotient_ring (subring_generated c OE) JE) tw
        ==> (!y y'. y IN OL /\ y' IN OE /\
                    ring_coset (subring_generated c OE) JE y' = tw y
                    ==> (rho < g y ==> g y' = g y) /\
                        (g y <= rho ==> g y' <= rho)) /\
            (!a. a IN ring_carrier(padic_integer_ring p)
                 ==> tw((h o padic_integer_inclusion p) a) =
                     ring_coset (subring_generated c OE) JE
                       ((h o padic_integer_inclusion p) a))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `kf:C->bool`; `OL:C->bool`]
    PADIC_FINITE_SUBFIELD_BALLS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dense" o EQT_INTRO o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ke:C->bool`; `rho:real`;
                 `OE:C->bool`; `JE:C->bool`]
    NONARCHIMEDEAN_BALL_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C. x IN OL <=> x IN kf /\ g x <= &1) /\
    (!x:C. x IN OE <=> x IN ke /\ g x <= &1) /\
    (!x:C. x IN JE <=> x IN ke /\ g x <= rho)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:C->bool`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ceq" o EQT_INTRO))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`th:C`; `ee:num`; `u:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "gp") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
        (CONJUNCTS_THEN2 (LABEL_TAC "valn") (K ALL_TAC)))))))))))))) THEN
  ABBREV_TAC `Q = quotient_ring (subring_generated c (OE:C->bool)) JE` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated c (OE:C->bool)) JE` THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c (OL:C->bool)) = OL /\
    ring_carrier(subring_generated c (OE:C->bool)) = OE`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (OE:C->bool),Q)
                      (cs:C->C->bool) /\
    ring_carrier(Q:(C->bool)ring) = IMAGE cs OE`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Q"; "cs"] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`; `JE:C->bool`]
        (CONJUNCT1 QUOTIENT_RING)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:C. x IN OL /\ y IN OL
             ==> tw(ring_mul c x y):C->bool = ring_mul Q (tw x) (tw y)) /\
    (!x y:C. x IN OL /\ y IN OL
             ==> tw(ring_add c x y) = ring_add Q (tw x) (tw y)) /\
    (!x:C n. x IN OL ==> tw(ring_pow c x n) = ring_pow Q (tw x) n) /\
    tw(ring_1 c) = ring_1 Q /\ tw(ring_0 c) = ring_0 Q /\
    (!n. tw(ring_of_num c n) = ring_of_num Q n) /\
    (!n. tw(ring_of_int c n) = ring_of_int Q n)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED;
                    RING_OF_INT_SUBRING_GENERATED] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:C. x IN OE /\ y IN OE
             ==> (cs:C->C->bool)(ring_mul c x y) =
                 ring_mul Q (cs x) (cs y)) /\
    (!x y:C. x IN OE /\ y IN OE
             ==> cs(ring_add c x y) = ring_add Q (cs x) (cs y)) /\
    (!x:C n. x IN OE ==> cs(ring_pow c x n) = ring_pow Q (cs x) n) /\
    cs(ring_1 c) = ring_1 Q /\ cs(ring_0 c) = ring_0 Q /\
    (!n. cs(ring_of_num c n) = ring_of_num Q n) /\
    (!n. cs(ring_of_int c n) = ring_of_int Q n)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED;
                    RING_OF_INT_SUBRING_GENERATED] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN kf /\ g x <= &1
          ==> ?x'. x' IN ke /\ g x' <= &1 /\ (cs:C->C->bool) x' = tw x`
  (LABEL_TAC "sur") THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`; `Q:(C->bool)ring`;
                   `tw:C->C->bool`; `x:C`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!sf:C->bool.
        sf subfield_of c
        ==> ring_1 c IN sf /\ ring_0 c IN sf /\
            (!n. ring_of_num c n IN sf) /\ (!n. ring_of_int c n IN sf) /\
            (!x. x IN sf ==> x IN ring_carrier c) /\
            (!x. x IN sf ==> ring_inv c x IN sf) /\
            (!x n. x IN sf ==> ring_pow c x n IN sf) /\
            (!x y. x IN sf /\ y IN sf ==> ring_mul c x y IN sf) /\
            (!x y. x IN sf /\ y IN sf ==> ring_add c x y IN sf) /\
            (!x y. x IN sf /\ y IN sf ==> ring_sub c x y IN sf))`
  (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `kf subfield_of (c:C ring)`))
             THEN
             STRIP_ASSUME_TAC
              (MATCH_MP th (ASSUME `ke subfield_of (c:C ring)`)))
  THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    UNDISCH_TAC `sf SUBSET ring_carrier(c:C ring)` THEN
    UNDISCH_TAC `sf subring_of (c:C ring)` THEN
    UNDISCH_TAC `sf subfield_of (c:C ring)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MESON_TAC[IN_SUBFIELD_1; IN_SUBFIELD_0; IN_SUBRING_NUM; IN_SUBRING_INT;
              SUBSET; IN_SUBFIELD_INV; IN_SUBFIELD_POW; IN_SUBFIELD_MUL;
              IN_SUBFIELD_ADD; IN_SUBFIELD_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real) (ring_1 c) = &1 /\ g(ring_0 c) = &0 /\ rho < &1 /\
    (!x:C. x IN ring_carrier c ==> &0 <= g x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_0] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN ke /\ g x <= &1 /\ y IN ke /\ g y <= &1 /\
            (cs:C->C->bool) x = cs y
            ==> g(ring_sub c x y) <= rho`
  (LABEL_TAC "cle" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ceq" (MP_TAC o SPECL [`x:C`; `y:C`] o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w':C. w IN kf /\ g w = &1 /\ w' IN ke /\ g w' <= &1 /\
             (cs:C->C->bool) w' = tw w
             ==> g w' = &1`
  (LABEL_TAC "U" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(w:C = ring_0 c)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(g:C->real)(ring_0 c) = &1` THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `wi:C = ring_inv c w` THEN
    SUBGOAL_THEN `(wi:C) IN kf /\ (g:C->real) wi = &1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "wi" THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_INV; REAL_INV_1];
      ALL_TAC] THEN
    USE_THEN "sur" (MP_TAC o SPEC `wi:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `wi':C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(w':C) IN ring_carrier c /\ (wi':C) IN ring_carrier c /\
      ring_mul c w' wi' IN ring_carrier c /\ ring_mul c w' wi' IN ke /\
      &0 <= (g:C->real) w' /\ &0 <= g wi'`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real) w' * g(wi':C) <= &1` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "cle" (MP_TAC o SPECL [`ring_mul c w' wi':C`; `ring_1 c:C`] o
                    EQT_ELIM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(tw:C->C->bool)(ring_mul c w wi)` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul c w wi:C = ring_1 c` SUBST1_TAC THENL
       [EXPAND_TAC "wi" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_mul c w' wi':C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_NEAR_ONE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    UNDISCH_TAC `&0 <= (g:C->real) w'` THEN
    UNDISCH_TAC `&0 <= (g:C->real) wi'` THEN
    UNDISCH_TAC `(g:C->real) w' <= &1` THEN
    UNDISCH_TAC `(g:C->real) wi' <= &1` THEN
    SPEC_TAC(`(g:C->real) wi'`,`b:real`) THEN
    SPEC_TAC(`(g:C->real) w'`,`a:real`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= &1 /\ &1 <= a ==> a = &1`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x':C. x' IN ke /\ g x' <= &1 /\ (cs:C->C->bool) x' = tw(th:C) /\
           g x' = g th`
  (X_CHOOSE_THEN `x':C` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `(th:C) IN kf /\ g th <= &1 /\ (u:C) IN kf /\ g u <= &1`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(u:C) IN OL` MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `(th:C) IN OL` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "sur" (MP_TAC o SPEC `th:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x':C` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "sur" (MP_TAC o SPEC `u:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(g:C->real) u' = &1` ASSUME_TAC THENL
     [USE_THEN "U" (MATCH_MP_TAC o EQT_ELIM) THEN EXISTS_TAC `u:C` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x':C) IN ring_carrier c /\ &0 <= (g:C->real) x' /\
      g(ring_pow c x' ee) <= &1`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(cs:C->C->bool)(ring_mul c u' (ring_pow c x' ee)) =
      ring_mul Q ((tw:C->C->bool) u) (ring_pow Q (tw th) ee)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `a:C = ring_mul c u' (ring_pow c x' ee)` THEN
    SUBGOAL_THEN
     `(a:C) IN ke /\ a IN ring_carrier c /\
      (g:C->real) a = g(x':C) pow ee /\
      ring_of_num c p IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; REAL_MUL_LID;
                   RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real) x' pow ee <= &1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tw:C->C->bool)(ring_mul c u (ring_pow c th ee)) =
      ring_mul Q (tw u) (ring_pow Q (tw th) ee)`
    MP_TAC THENL
     [FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_of_num c p:C`)) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    USE_THEN "cle" (MP_TAC o SPECL [`a:C`; `ring_of_num c p:C`] o
                    EQT_ELIM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE]; DISCH_TAC] THEN
    MATCH_MP_TAC REAL_POW_EQ THEN
    EXISTS_TAC `ee:num` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_of_num c p:C`;
                   `ring_sub c a (ring_of_num c p):C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add c (ring_of_num c p) (ring_sub c a (ring_of_num c p)):C = a`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(a:C) IN ring_carrier c` THEN
      UNDISCH_TAC `ring_of_num c p:C IN ring_carrier c` THEN
      SPEC_TAC(`ring_of_num c p:C`,`b:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(th:C) IN kf /\ g th <= &1 /\ th IN ring_carrier c /\
    (x':C) IN ring_carrier c /\ &0 <= g x' /\
    (!n. g(ring_pow c x' n) <= &1) /\ (!n. g(ring_pow c th n) <= &1)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(th:C) IN kf /\ g th <= &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(th:C) IN OL` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(th:C) IN ring_carrier c /\ (x':C) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (g:C->real) x'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:C`; `y':C`] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_CASES_TAC `y:C = ring_0 c` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_0 c:C`)) THEN
      USE_THEN "cle" (MP_TAC o SPECL [`y':C`; `ring_0 c:C`] o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub c y' (ring_0 c):C = y'` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUB_RZERO THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "valn" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (ASSUME_TAC o SYM)) THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier c /\ (y':C) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (g:C->real) y` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow c (th:C) n IN kf /\ ring_pow c th n IN ring_carrier c /\
      (g:C->real)(ring_pow c th n) = g(y:C) /\
      ~(ring_pow c th n = ring_0 c)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; RING_POW] THEN
      DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:C. w IN kf /\ g w = &1 /\ w IN ring_carrier c /\
            ring_mul c (ring_pow c th n) w = y`
    (X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_mul c y (ring_inv c (ring_pow c (th:C) n))` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_INV;
                   RING_MUL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`c:C ring`; `ring_pow c (th:C) n`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_inv c (ring_pow c (th:C) n) IN ring_carrier c`
      MP_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      UNDISCH_TAC `(y:C) IN ring_carrier c` THEN
      UNDISCH_TAC `ring_pow c (th:C) n IN ring_carrier c` THEN
      SPEC_TAC(`ring_inv c (ring_pow c (th:C) n)`,`i:C`) THEN
      SPEC_TAC(`ring_pow c (th:C) n`,`q:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(tw:C->C->bool) y = ring_mul Q (ring_pow Q (tw th) n) (tw w)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `y:C`
        then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]
        else failwith "") THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    USE_THEN "sur" (MP_TAC o SPEC `w:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w':C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(g:C->real) w' = &1` ASSUME_TAC THENL
     [USE_THEN "U" (MATCH_MP_TAC o EQT_ELIM) THEN EXISTS_TAC `w:C` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?b:C. b IN ke /\ b IN ring_carrier c /\ (g:C->real) b = g(y:C) /\
            (cs:C->C->bool) b = tw y`
    (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_mul c (ring_pow c x' n) w':C` THEN
      SUBGOAL_THEN `(w':C) IN ring_carrier c` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW;
                   RING_MUL; REAL_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "cle" (MP_TAC o SPECL [`y':C`; `b:C`] o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `b:C`; `ring_sub c y' b:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `b:C`; `ring_sub c y' b:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    SUBGOAL_THEN `ring_add c b (ring_sub c y' b):C = y'` SUBST1_TAC THENL
     [UNDISCH_TAC `(y':C) IN ring_carrier c` THEN
      UNDISCH_TAC `(b:C) IN ring_carrier c` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(g:C->real)(ring_of_num c p)`; `rho:real`]
    REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  USE_THEN "dense" (MP_TAC o SPECL [`n:num`; `a:num->int->bool`] o
                    EQT_ELIM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:int` (X_CHOOSE_THEN `d:num->int->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `a:num->int->bool`]
    PADIC_INTEGERS_UNIT_BALL) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `d:num->int->bool`]
    PADIC_INTEGERS_UNIT_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) d`,`ud:C`) THEN
  SPEC_TAC(`((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) a`,`ua:C`) THEN
  MAP_EVERY X_GEN_TAC [`ua:C`; `ud:C`] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(LABEL_TAC "deq") THEN
  SUBGOAL_THEN `(ua:C) IN kf /\ ua IN ke /\ (ud:C) IN kf /\ ud IN ke`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
             (ring_carrier(padic_number_field p)) SUBSET kf`;
      `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
             (ring_carrier(padic_number_field p)) SUBSET ke`;
      `(ua:C) IN IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                       (ring_carrier(padic_number_field p))`;
      `(ud:C) IN IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                       (ring_carrier(padic_number_field p))`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "sur" (MP_TAC o SPEC `ud:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_pow c (ring_of_num c p) n IN kf /\
    ring_pow c (ring_of_num c p) n IN ke /\
    ring_pow c (ring_of_num c p) n IN ring_carrier c /\
    (g:C->real)(ring_pow c (ring_of_num c p) n) < rho /\
    g(ring_pow c (ring_of_num c p) n) <= &1 /\
    &0 <= g(ring_pow c (ring_of_num c p) n) /\
    (d':C) IN ring_carrier c /\
    g(ring_of_int c N:C) <= &1 /\ ring_of_int c N IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; RING_OF_NUM; RING_POW; RING_OF_INT;
                 REAL_POW_LE; REAL_LT_IMP_LE;
                 NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cs:C->C->bool)(ring_pow c (ring_of_num c p) n) =
    tw(ring_pow c (ring_of_num c p) n)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `Pn:C = ring_pow c (ring_of_num c p) n` THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_mul c Pn ud) <= &1 /\ g(ring_mul c Pn d') <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(tw:C->C->bool) ua =
    ring_add Q (ring_of_int Q N) (ring_mul Q (tw Pn) (tw ud))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ua:C = ring_add c (ring_of_int c N) (ring_mul c Pn ud)`
    SUBST1_TAC THENL
     [USE_THEN "deq" MP_TAC THEN
      SUBGOAL_THEN `ring_mul c Pn ud:C IN ring_carrier c` MP_TAC THENL
       [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      UNDISCH_TAC `(ua:C) IN ring_carrier c` THEN
      UNDISCH_TAC `ring_of_int c N:C IN ring_carrier c` THEN
      SPEC_TAC(`ring_mul c Pn ud:C`,`m:C`) THEN
      SPEC_TAC(`ring_of_int c N:C`,`ni:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "deq" (K ALL_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m:C. m IN ke /\ g m <= &1 /\ (cs:C->C->bool) m = tw(ua:C) /\
          g(ring_sub c m ua) <= rho`
  (X_CHOOSE_THEN `m:C` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_add c (ring_of_int c N) (ring_mul c Pn d'):C` THEN
    SUBGOAL_THEN
     `ring_sub c (ring_add c (ring_of_int c N) (ring_mul c Pn d')) ua:C =
      ring_mul c Pn (ring_sub c d' ud)`
    SUBST1_TAC THENL
     [USE_THEN "deq" MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(d':C) IN ring_carrier c`; `(ud:C) IN ring_carrier c`;
        `(Pn:C) IN ring_carrier c`; `(ua:C) IN ring_carrier c`;
        `ring_of_int c N:C IN ring_carrier c`] THEN
      SPEC_TAC(`ring_of_int c N:C`,`ni:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "deq" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `(g:C->real)(ring_add c (ring_of_int c N) (ring_mul c Pn d')) <= &1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_of_int c N:C`;
                     `ring_mul c Pn d':C`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
      ASM_SIMP_TAC[RING_MUL] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB] THEN
    TRANS_TAC REAL_LE_TRANS `(g:C->real) Pn * &1` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `d':C`; `ud:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `(cs:C->C->bool) m`)) THEN
  USE_THEN "ceq" (MP_TAC o SPECL [`m:C`; `ua:C`] o EQT_ELIM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exponents of the lifting lemma: if ee p < N (p - 1) then ee < N and   *)
(* ee < (p - 1) (N - ee).                                                    *)
(* ------------------------------------------------------------------------- *)

let LIFTING_EXPONENT_ARITH = prove
 (`!p ee N. 2 <= p /\ ee * p < N * (p - 1)
            ==> ee < N /\ ee < (p - 1) * (N - ee)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q. p = q + 1 /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `p - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB; LEFT_ADD_DISTRIB; MULT_CLAUSES]) THEN
  REWRITE_TAC[ADD_SUB] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `N * q <= ee * q` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ASM_ARITH_TAC];
    DISCH_TAC THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[RIGHT_SUB_DISTRIB] THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A bound for c x from bounds of the two terms of x <= max a b.             *)
(* ------------------------------------------------------------------------- *)

let REAL_LE_LMUL_MAX_BOUND = prove
 (`!c x a b t r.
        &0 <= c /\ c <= &1 /\ &0 <= b /\ x <= max a b /\ a <= t /\ b <= r /\
        c * t <= r
        ==> c * x <= r`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(c:real) * max a b` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL] THEN
  DISJ_CASES_TAC(REAL_ARITH `max (a:real) b = a \/ max a b = b`) THEN
  ASM_REWRITE_TAC[] THENL
   [TRANS_TAC REAL_LE_TRANS `(c:real) * t` THEN ASM_SIMP_TAC[REAL_LE_LMUL];
    TRANS_TAC REAL_LE_TRANS `&1 * b` THEN ASM_SIMP_TAC[REAL_LE_RMUL] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lifting a point modulo a ball. E a subfield of c over Q_p, JE the ball of *)
(* a radius rho < |p|^(p/(p-1)) in its integers OE, and fq a homomorphism of *)
(* Z_p-algebras from the Hopf algebra into OE / JE (a point modulo the       *)
(* ball). Then there is a point with values in E that is congruent to fq     *)
(* modulo the ball of radius rho / |p|: a linear lift of fq on a basis has   *)
(* its values in a finite subfield of E, whose integers are complete, and    *)
(* the lifting lemma applies there.                                          *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_LIFT_MODULO_BALL = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b ke rho OE JE fq.
        prime p /\ algebraically_closed_field c /\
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
        group_pow (hopf_point_group (padic_integer_ring p,s,s) (hs,hs)
                    (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) p =
        group_id (hopf_point_group (padic_integer_ring p,s,s) (hs,hs)
                   (d,e,i)) /\
        ke subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET ke /\
        &0 < rho /\ rho pow (p - 1) < g(ring_of_num c p) pow p /\
        OE = {x | x IN ke /\ g x <= &1} /\ JE = {x | x IN ke /\ g x <= rho} /\
        ring_homomorphism
          (s,quotient_ring (subring_generated c OE) JE) fq /\
        (!a. a IN ring_carrier(padic_integer_ring p)
             ==> fq(hs a) =
                 ring_coset (subring_generated c OE) JE
                   ((h o padic_integer_inclusion p) a))
        ==> ?P. P IN hopf_points (padic_integer_ring p,s,c)
                      (hs,h o padic_integer_inclusion p) /\
                (!x. x IN ring_carrier s ==> P x IN ke) /\
                (!x y. x IN ring_carrier s /\ y IN ke /\ g y <= &1 /\
                       ring_coset (subring_generated c OE) JE y = fq x
                       ==> g(ring_of_num c p) * g(ring_sub c (P x) y)
                           <= rho)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO) STRIP_ASSUME_TAC))))) THEN
  ASSUM_LIST(fun ths -> MP_TAC(REWRITE_RULE ths
   (ISPECL [`p:num`; `c:C ring`;
            `h:((num->int->bool)#(num->int->bool)->bool)->C`;
            `g:C->real`] PADIC_INTEGERS_UNIT_BALL))) THEN
  DISCH_THEN(LABEL_TAC "ub" o EQT_INTRO) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `rho < &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `p - 1` o MATCH_MP REAL_POW_LE_1) THEN
    MP_TAC(ISPECL [`p:num`; `(g:C->real)(ring_of_num c p)`]
      REAL_POW_1_LT) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ke:C->bool`; `rho:real`;
                 `OE:C->bool`; `JE:C->bool`]
    NONARCHIMEDEAN_BALL_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C. x IN OE <=> x IN ke /\ g x <= &1) /\
    (!x:C. x IN JE <=> x IN ke /\ g x <= rho)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:C->bool`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ceq" o EQT_INTRO))) THEN
  ABBREV_TAC `Q = quotient_ring (subring_generated c (OE:C->bool)) JE` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated c (OE:C->bool)) JE` THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (OE:C->bool)) = OE`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (OE:C->bool),Q)
                      (cs:C->C->bool) /\
    ring_carrier(Q:(C->bool)ring) = IMAGE cs OE`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Q"; "cs"] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`; `JE:C->bool`]
        (CONJUNCT1 QUOTIENT_RING)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:C. x IN OE /\ y IN OE
             ==> (cs:C->C->bool)(ring_mul c x y) =
                 ring_mul Q (cs x) (cs y)) /\
    (!x y:C. x IN OE /\ y IN OE
             ==> cs(ring_add c x y) = ring_add Q (cs x) (cs y)) /\
    cs(ring_1 c) = ring_1 Q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN ke /\ g x <= &1 /\ y IN ke /\ g y <= &1 /\
            (cs:C->C->bool) x = cs y
            ==> g(ring_sub c x y) <= rho`
  (LABEL_TAC "cle" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ceq" (MP_TAC o SPECL [`x:C`; `y:C`] o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET o
      REWRITE_RULE[algebra_module]) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?lft:B->C. !y. y IN b
                   ==> lft y IN ke /\ g(lft y) <= &1 /\
                       (cs:C->C->bool)(lft y) = fq y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:(C->bool)ring`; `fq:B->C->bool`; `y:B`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  SUBGOAL_THEN
   `?kf. kf subfield_of (c:C ring) /\
         IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field p)) SUBSET kf /\
         (!y. y IN b ==> (lft:B->C) y IN kf) /\
         finite_extension(padic_number_field p,subfield_generated c kf) h /\
         (!x:C. x IN kf ==> x IN ke)`
  (X_CHOOSE_THEN `kf:C->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `ring_carrier
       (subfield_generated c
         (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                (ring_carrier(padic_number_field p)) UNION
          IMAGE (lft:B->C) b))` THEN
    SUBGOAL_THEN `!y. y IN b ==> (lft:B->C) y IN ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION] THEN
      DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PADIC_FINITE_SUBSET_FINITE_EXTENSION THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[UNION_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> (u:(num->int->bool)->C) a IN kf /\ u a IN ke /\
            g(u a) <= &1 /\ u a IN ring_carrier c`
  (LABEL_TAC "ubk") THENL
   [X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
    USE_THEN "ub" (MP_TAC o SPEC `a:num->int->bool` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
             (ring_carrier(padic_number_field p)) SUBSET kf`;
      `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
             (ring_carrier(padic_number_field p)) SUBSET ke`;
      `(u:(num->int->bool)->C) a IN
       IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
             (ring_carrier(padic_number_field p))`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `kf:C->bool`;
                 `{x:C | x IN kf /\ g x <= &1}`]
    PADIC_FINITE_SUBFIELD_BALLS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Ok = {x:C | x IN kf /\ g x <= &1}` THEN
  SUBGOAL_THEN `!x:C. x IN Ok <=> x IN kf /\ g x <= &1` ASSUME_TAC THENL
   [EXPAND_TAC "Ok" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = "Ok")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`th:C`; `ee:num`; `uu:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "gp") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ball0")
        (CONJUNCTS_THEN2 (K ALL_TAC)
          (MP_TAC o SPEC `rho:real`)))))))))))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ee < N1 /\ ee < (p - 1) * (N1 - ee)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LIFTING_EXPONENT_ARITH THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(g:C->real) th`; `N1 * (p - 1)`; `ee * p`]
      REAL_POW_MONO_INV_LT_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LET_TRANS `rho pow (p - 1)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `n = N1 - ee` THEN
  SUBGOAL_THEN `n + ee = N1` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (Ok:C->bool)) = Ok`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:C) IN kf /\ g th <= &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(th:C) IN Ok` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!sf:C->bool.
        sf subfield_of c
        ==> ring_1 c IN sf /\
            (!x. x IN sf ==> x IN ring_carrier c) /\
            (!x y. x IN sf /\ y IN sf ==> ring_mul c x y IN sf) /\
            (!x y. x IN sf /\ y IN sf ==> ring_sub c x y IN sf))`
  (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `kf subfield_of (c:C ring)`))
             THEN
             STRIP_ASSUME_TAC
              (MATCH_MP th (ASSUME `ke subfield_of (c:C ring)`)))
  THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    UNDISCH_TAC `sf SUBSET ring_carrier(c:C ring)` THEN
    UNDISCH_TAC `sf subfield_of (c:C ring)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MESON_TAC[IN_SUBFIELD_1; SUBSET; IN_SUBFIELD_MUL; IN_SUBFIELD_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,subring_generated c (Ok:C->bool))
      (u:(num->int->bool)->C) /\
    ring_homomorphism(padic_integer_ring p,subring_generated c (OE:C->bool))
      (u:(num->int->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THEN X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
    USE_THEN "ubk" (MP_TAC o SPEC `a:num->int->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u0:B->C.
        (!x. x IN ring_carrier s ==> u0 x IN kf /\ g(u0 x) <= &1) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> u0(ring_add s x y) = ring_add c (u0 x) (u0 y)) /\
        (!a x. a IN ring_carrier(padic_integer_ring p) /\
               x IN ring_carrier s
               ==> u0(ring_mul s (hs a) x) = ring_mul c (u a) (u0 x)) /\
        (!y. y IN b ==> u0 y = lft y) /\
        module_homomorphism (padic_integer_ring p)
          (algebra_module (padic_integer_ring p,s) hs,
           algebra_module (padic_integer_ring p,subring_generated c Ok) u)
          u0`
  (X_CHOOSE_THEN `u0:B->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mh" o EQT_INTRO)))))) THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `ring_additive_group (s:B ring)`;
      `\(a:num->int->bool) (x:B). ring_mul s (hs a) x`;
      `ring_additive_group (subring_generated c (Ok:C->bool))`;
      `\(a:num->int->bool) (x:C).
          ring_mul (subring_generated c Ok)
                   ((u:(num->int->bool)->C) a) x`;
      `b:B->bool`; `lft:B->C`] MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                     `hs:(num->int->bool)->B`] MODULE_ALGEBRA_MODULE) THEN
      MP_TAC(ISPECL [`padic_integer_ring p`;
                     `subring_generated c (Ok:C->bool)`;
                     `u:(num->int->bool)->C`] MODULE_ALGEBRA_MODULE) THEN
      UNDISCH_TAC
       `module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s)
           (hs:(num->int->bool)->B)) b` THEN
      ASM_REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u0:B->C` THEN
    REWRITE_TAC[algebra_module; module_homomorphism; GROUP_HOMOMORPHISM;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier s ==> (cs:C->C->bool)(u0 x) = fq x`
  (LABEL_TAC "cu") THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `ring_additive_group (s:B ring)`;
      `\(a:num->int->bool) (x:B). ring_mul s (hs a) x`;
      `ring_additive_group (Q:(C->bool)ring)`;
      `\(a:num->int->bool) (z:C->bool).
          ring_mul Q ((cs:C->C->bool)((u:(num->int->bool)->C) a)) z`;
      `b:B->bool`; `\x:B. (cs:C->C->bool)(u0 x)`; `fq:B->C->bool`]
     MODULE_HOMOMORPHISM_EQ_ON_BASIS) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                     `hs:(num->int->bool)->B`] MODULE_ALGEBRA_MODULE) THEN
      ASM_REWRITE_TAC[algebra_module];
      MP_TAC(ISPECL [`padic_integer_ring p`; `Q:(C->bool)ring`;
                     `\a:num->int->bool.
                         (cs:C->C->bool)((u:(num->int->bool)->C) a)`]
        MODULE_ALGEBRA_MODULE) THEN
      REWRITE_TAC[algebra_module] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ
       (ASSUME `ring_homomorphism
                 (padic_integer_ring p,subring_generated c (OE:C->bool))
                 (u:(num->int->bool)->C)`)
       (ASSUME `ring_homomorphism (subring_generated c (OE:C->bool),Q)
                 (cs:C->C->bool)`))) THEN
      REWRITE_TAC[o_DEF];
      UNDISCH_TAC
       `module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s)
           (hs:(num->int->bool)->B)) b` THEN
      REWRITE_TAC[algebra_module];
      REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM;
                  RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        EXISTS_TAC `(u0:B->C) x` THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM;
                  RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL [`s:B ring`; `Q:(C->bool)ring`; `fq:B->C->bool`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`s:B ring`; `Q:(C->bool)ring`; `fq:B->C->bool`]
        RING_HOMOMORPHISM_ADD) THEN
      MP_TAC(ISPECL [`s:B ring`; `Q:(C->bool)ring`; `fq:B->C->bool`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `!a. a IN ring_carrier(padic_integer_ring p)
            ==> (hs:(num->int->bool)->B) a IN ring_carrier s`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:B. x IN ring_carrier s /\ y IN ring_carrier s
             ==> (fq:B->C->bool)(ring_mul s x y) =
                 ring_mul Q (fq x) (fq y)) /\
    fq(ring_1 s) = ring_1 Q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `Q:(C->bool)ring`; `fq:B->C->bool`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:(C->bool)ring`; `fq:B->C->bool`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN ring_carrier s
           ==> (u0:B->C) x IN ke /\ u0 x IN ring_carrier c) /\
    (!x y:B. x IN ring_carrier s /\ y IN ring_carrier s
             ==> g(ring_mul c ((u0:B->C) x) (u0 y)) <= &1) /\
    (g:C->real)(ring_1 c) = &1 /\
    (!x:C. x IN ring_carrier c ==> &0 <= g x)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ c /\ d /\ (a /\ d ==> b) ==> a /\ b /\ c /\ d`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_1] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c (u0(ring_1 s:B)) (ring_1 c)) <= rho /\
    (!x y:B. x IN ring_carrier s /\ y IN ring_carrier s
             ==> g(ring_sub c (u0(ring_mul s x y))
                              (ring_mul c (u0 x) (u0 y))) <= rho)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "cle" (MATCH_MP_TAC o EQT_ELIM) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN kf /\ (g:C->real) x <= rho
          ==> x IN ideal_generated (subring_generated c Ok)
                     {ring_pow c th N1}`
  (LABEL_TAC "inid") THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    USE_THEN "ball0" (MP_TAC o SPECL [`x:C`; `N1:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:B ring`; `subring_generated c (Ok:C->bool)`;
    `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
    `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`; `i:B->B`;
    `p:num`; `th:C`; `uu:C`; `ee:num`; `n:num`; `u0:B->C`]
    HOPF_POINTS_LIFT_KILLED_BY_PRIME_ALGEBRA) THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "inid" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1; RING_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B->C`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "near"))) THEN
  REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN EXISTS_TAC `P:B->C` THEN
  ASM_REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:B->C) x IN kf /\ g(P x) <= &1 /\ P x IN ring_carrier c /\
    (u0:B->C) x IN kf /\ g(u0 x) <= &1 /\ u0 x IN ring_carrier c /\
    (y:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c (P x) (u0(x:B))) <= g(th:C) pow n`
  ASSUME_TAC THENL
   [USE_THEN "ball0" (MP_TAC o SPECL
     [`ring_sub c ((P:B->C) x) (u0 x):C`; `n:num`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(P:B->C) x`; `(u0:B->C) x`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "near" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_sub c (u0(x:B)) y) <= rho` ASSUME_TAC THENL
   [USE_THEN "cle" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                 `ring_sub c ((P:B->C) x) (u0 x):C`;
                 `ring_sub c ((u0:B->C) x) y:C`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN
   `ring_add c (ring_sub c ((P:B->C) x) (u0 x)) (ring_sub c (u0 x) y):C =
    ring_sub c (P x) y`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(y:C) IN ring_carrier c`; `(u0:B->C) x IN ring_carrier c`;
      `(P:B->C) x IN ring_carrier c`] THEN
    SPEC_TAC(`(u0:B->C) x`,`v:C`) THEN SPEC_TAC(`(P:B->C) x`,`w:C`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LMUL_MAX_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`(g:C->real)(ring_sub c ((P:B->C) x) (u0 x))`;
    `(g:C->real)(ring_sub c ((u0:B->C) x) y)`;
    `(g:C->real) th pow n`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RING_SUB] THEN
  USE_THEN "gp" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM REAL_POW_ADD] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Three facts on real numbers for the comparison of balls.                  *)
(* ------------------------------------------------------------------------- *)

let REAL_LE_LMUL_MAX = prove
 (`!c x a b r.
        &0 <= c /\ x <= max a b /\ c * a <= r /\ c * b <= r ==> c * x <= r`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(c:real) * max a b` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL] THEN
  DISJ_CASES_TAC(REAL_ARITH `max (a:real) b = a \/ max a b = b`) THEN
  ASM_REWRITE_TAC[]);;

let REAL_BALL_TRANSFER = prove
 (`!c G G' r.
        &0 <= c /\ c <= &1 /\ &0 <= G /\ c * G' <= r /\
        (r < G ==> G' = G) /\ (G <= r ==> G' <= r)
        ==> c * G <= r`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `r < G \/ (G:real) <= r`) THENL
   [SUBGOAL_THEN `G':real = G` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    TRANS_TAC REAL_LE_TRANS `&1 * (G:real)` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL] THEN ASM_REAL_ARITH_TAC]);;

let REAL_RADIUS_EXPONENT_BOUND = prove
 (`!x gp rho p ee N.
        &0 < x /\ x < &1 /\ &0 < gp /\ &0 < rho /\ 2 <= p /\
        rho pow (p - 1) < gp pow p /\ x pow ee = gp /\
        x pow N <= rho / gp
        ==> ee < (p - 1) * N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`x:real`; `ee:num`; `(p - 1) * N`]
    REAL_POW_MONO_INV_LE_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `x pow ((p - 1) * N) < gp` MP_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM REAL_POW_POW] THEN
  TRANS_TAC REAL_LET_TRANS `(rho / gp) pow (p - 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_DIV; REAL_LT_LDIV_EQ; REAL_POW_LT] THEN
  SUBGOAL_THEN `gp * gp pow (p - 1) = gp pow p`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fontaine's property. A point composed with the homomorphism tw is a point *)
(* modulo the ball of E and lifts to a point with values in E; two points    *)
(* with the same lift are congruent modulo the ball of radius rho / |p| of   *)
(* the field of the points, hence equal. As the points are finitely many,    *)
(* every point is such a lift, and so has its values in E.                   *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_FONTAINE_PROPERTY = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i ke rho tw.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ke subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET ke /\
        &0 < rho /\ rho pow (p - 1) < g(ring_of_num c p) pow p /\
        ring_homomorphism
         (subring_generated c
           {x | x IN ring_carrier
                  (subfield_generated c
                    (IMAGE h (ring_carrier(padic_number_field p)) UNION
                     {q x | q IN hopf_points (padic_integer_ring p,s,c)
                                   (hs,h o padic_integer_inclusion p) /\
                            x IN ring_carrier s})) /\
                g x <= &1},
          quotient_ring (subring_generated c {x | x IN ke /\ g x <= &1})
                        {x | x IN ke /\ g x <= rho}) tw
        ==> ring_carrier
             (subfield_generated c
               (IMAGE h (ring_carrier(padic_number_field p)) UNION
                {q x | q IN hopf_points (padic_integer_ring p,s,c)
                              (hs,h o padic_integer_inclusion p) /\
                       x IN ring_carrier s})) SUBSET ke`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "kill")
         STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] FLAT_POINTS_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  SUBGOAL_THEN
   `!q:B->C. q IN hopf_points (padic_integer_ring p,s,c) (hs,u) <=>
             q IN EXTENSIONAL (ring_carrier s) /\
             ring_homomorphism (s,c) q /\
             (!a. a IN ring_carrier(padic_integer_ring p)
                  ==> q(hs a) = u a)`
  (LABEL_TAC "gam" o EQT_INTRO) THENL
   [REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism]; ALL_TAC] THEN
  ABBREV_TAC
   `Gam = hopf_points (padic_integer_ring p,s:B ring,c:C ring)
            (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ubc") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "gval")
      (X_CHOOSE_THEN `b:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2
          (fun th -> ASSUME_TAC th THEN
                     ASSUME_TAC(REWRITE_RULE[SUBSET] th))
          ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`; `p:num`]
    HOPF_GENERIC_POINT_POW_EQ_ID_CHAR_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  REMOVE_THEN "kill" (K ALL_TAC) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  SUBGOAL_THEN
   `!q y. q IN Gam /\ y IN b ==> (q:B->C) y IN ring_carrier c`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(padic_number_field p)
        ==> (h:((num->int->bool)#(num->int->bool)->bool)->C) x IN
            ring_carrier c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?kf. kf subfield_of (c:C ring) /\
         IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field p)) SUBSET kf /\
         finite_extension(padic_number_field p,subfield_generated c kf) h /\
         (!q x. q IN Gam /\ x IN ring_carrier s ==> (q:B->C) x IN kf) /\
         ring_carrier
          (subfield_generated c
            (IMAGE h (ring_carrier(padic_number_field p)) UNION
             {(q:B->C) x | q IN Gam /\ x IN ring_carrier s})) = kf`
  (X_CHOOSE_THEN `kf:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pk") SUBST_ALL_TAC))))) THENL
   [EXISTS_TAC
     `ring_carrier
       (subfield_generated c
         (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                (ring_carrier(padic_number_field p)) UNION
          {(q:B->C) y | q IN Gam /\ y IN b}))` THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC(TAUT
     `a /\ b /\ c /\ (a /\ b ==> d /\ e) ==> a /\ b /\ c /\ d /\ e`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC PADIC_FINITE_SUBSET_FINITE_EXTENSION THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      MP_TAC(ISPECL [`\(q:B->C) (y:B). q y`; `Gam:(B->C)->bool`;
                     `\q:B->C. b:B->bool`] FINITE_PRODUCT_DEPENDENT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `d /\ (d ==> e) ==> d /\ e`) THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:B->C`; `x:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                     `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                     `b:B->bool`; `x:B`] HOPF_POINTS_SPANNING_EXPANSION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B->num->int->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `q:B->C` o CONJUNCT2))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IN_SUBFIELD_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        USE_THEN "ubc" (MP_TAC o SPEC `(a:B->num->int->bool) y`) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          DISJ2_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC [`q:B->C`; `y:B`] THEN ASM_REWRITE_TAC[]]];
      DISCH_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
      ASM_REWRITE_TAC[UNION_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
        MAP_EVERY X_GEN_TAC [`q:B->C`; `y:B`] THEN STRIP_TAC THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          DISJ2_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC [`q:B->C`; `y:B`] THEN ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `rho < (g:C->real)(ring_of_num c p)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p - 1`; `(g:C->real)(ring_of_num c p)`; `rho:real`]
      REAL_POW_LE2) THEN
    MP_TAC(ISPECL [`p:num`; `p - 1`; `(g:C->real)(ring_of_num c p)`]
      REAL_POW_MONO_INV) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `p - 1 <= p`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rho < &1 /\ rho <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `kf:C->bool`;
                 `{x:C | x IN kf /\ g x <= &1}`; `ke:C->bool`; `rho:real`;
                 `{x:C | x IN ke /\ g x <= &1}`;
                 `{x:C | x IN ke /\ (g:C->real) x <= rho}`; `tw:C->C->bool`]
    PADIC_BALL_QUOTIENT_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "star" o EQT_INTRO o REWRITE_RULE[IN_ELIM_THM])
   (LABEL_TAC "twu" o EQT_INTRO o REWRITE_RULE
     [ASSUME `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p = u`])) THEN
  ASSUM_LIST(fun ths -> MP_TAC(REWRITE_RULE ths
   (ISPECL [`p:num`; `c:C ring`;
            `h:((num->int->bool)#(num->int->bool)->bool)->C`;
            `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
            `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
            `i:B->B`; `b:B->bool`; `ke:C->bool`; `rho:real`;
            `{x:C | x IN ke /\ g x <= &1}`;
            `{x:C | x IN ke /\ (g:C->real) x <= rho}`]
     FLAT_POINTS_LIFT_MODULO_BALL))) THEN
  DISCH_THEN(LABEL_TAC "lift" o EQT_INTRO) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `kf:C->bool`;
                 `{x:C | x IN kf /\ g x <= &1}`]
    PADIC_FINITE_SUBFIELD_BALLS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ke:C->bool`; `rho:real`;
                 `{x:C | x IN ke /\ g x <= &1}`;
                 `{x:C | x IN ke /\ (g:C->real) x <= rho}`]
    NONARCHIMEDEAN_BALL_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `OL = {x:C | x IN kf /\ g x <= &1}` THEN
  ABBREV_TAC `OE = {x:C | x IN ke /\ g x <= &1}` THEN
  ABBREV_TAC `JE = {x:C | x IN ke /\ (g:C->real) x <= rho}` THEN
  SUBGOAL_THEN
   `(!x:C. x IN OL <=> x IN kf /\ g x <= &1) /\
    (!x:C. x IN OE <=> x IN ke /\ g x <= &1) /\
    (!x:C. x IN JE <=> x IN ke /\ g x <= rho)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["OL"; "OE"; "JE"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ceq" o EQT_INTRO))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`th:C`; `ee:num`; `uu:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "gp") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2
         (ASSUME_TAC o REWRITE_RULE
           [ASSUME `!x:C. x IN OL <=> x IN kf /\ g x <= &1`])
        (CONJUNCTS_THEN2 (LABEL_TAC "ball0")
        (CONJUNCTS_THEN2 (K ALL_TAC)
          (MP_TAC o SPEC `rho / (g:C->real)(ring_of_num c p)`
          )))))))))))))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ballN" o EQT_INTRO)))) THEN
  ABBREV_TAC `Q = quotient_ring (subring_generated c (OE:C->bool)) JE` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated c (OE:C->bool)) JE` THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c (OE:C->bool)) = OE /\
    ring_carrier(subring_generated c (OL:C->bool)) = OL`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (OE:C->bool),Q)
                      (cs:C->C->bool) /\
    ring_carrier(Q:(C->bool)ring) = IMAGE cs OE`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Q"; "cs"] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`; `JE:C->bool`]
        (CONJUNCT1 QUOTIENT_RING)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:C. (x IN ke /\ g x <= &1) /\ y IN ke /\ g y <= &1
             ==> (cs:C->C->bool)(ring_sub c x y) =
                 ring_sub Q (cs x) (cs y)) /\
    (!x y:C. (x IN kf /\ g x <= &1) /\ y IN kf /\ g y <= &1
             ==> (tw:C->C->bool)(ring_sub c x y) =
                 ring_sub Q (tw x) (tw y)) /\
    (!x:C. x IN kf /\ g x <= &1
           ==> ?y. (y IN ke /\ g y <= &1) /\ (cs:C->C->bool) y = tw x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "csub" o EQT_INTRO)
    (CONJUNCTS_THEN2 (LABEL_TAC "tsub" o EQT_INTRO)
      (LABEL_TAC "tlift" o EQT_INTRO))) THENL
   [MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`;
                   `Q:(C->bool)ring`; `cs:C->C->bool`]
     RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`subring_generated c (OL:C->bool)`;
                   `Q:(C->bool)ring`; `tw:C->C->bool`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED; IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "ic") THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    REMOVE_THEN "ic" (MP_TAC o SPEC `x:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!sf:C->bool.
        sf subfield_of c
        ==> (!x. x IN sf ==> x IN ring_carrier c) /\
            (!x y. x IN sf /\ y IN sf ==> ring_sub c x y IN sf))`
  (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `kf subfield_of (c:C ring)`))
             THEN
             STRIP_ASSUME_TAC
              (MATCH_MP th (ASSUME `ke subfield_of (c:C ring)`)))
  THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    UNDISCH_TAC `sf SUBSET ring_carrier(c:C ring)` THEN
    UNDISCH_TAC `sf subfield_of (c:C ring)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MESON_TAC[SUBSET; IN_SUBFIELD_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN ring_carrier c ==> &0 <= g x` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN ring_carrier c /\ y IN ring_carrier c /\
            g x <= &1 /\ g y <= &1
            ==> g(ring_sub c x y) <= &1`
  (LABEL_TAC "sub1" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `x:C`; `y:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:C->real) x <= &1` THEN
    UNDISCH_TAC `(g:C->real) y <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:C) IN kf /\ g th <= &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(th:C) IN OL` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ee < (p - 1) * N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_RADIUS_EXPONENT_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`(g:C->real) th`; `(g:C->real)(ring_of_num c p)`; `rho:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,subring_generated c (OL:C->bool))
      (u:(num->int->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
    USE_THEN "ubc" (MP_TAC o SPEC `a:num->int->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN Gam
        ==> ring_homomorphism (s,subring_generated c (OL:C->bool))
                              (P:B->C) /\
            (!a. a IN ring_carrier(padic_integer_ring p)
                 ==> P(hs a) = (u:(num->int->bool)->C) a) /\
            P IN hopf_points
                  (padic_integer_ring p,s,subring_generated c OL) (hs,u)`
  (LABEL_TAC "pt" o EQT_INTRO) THENL
   [X_GEN_TAC `P:B->C` THEN DISCH_TAC THEN
    USE_THEN "gam" (MP_TAC o SPEC `P:B->C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    (CONJ_TAC THENL
      [USE_THEN "pk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
       USE_THEN "gval" (MP_TAC o SPECL [`P:B->C`; `x:B`]) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?lf:(B->C)->B->C.
        !P. P IN Gam
            ==> lf P IN Gam /\
                (!x. x IN ring_carrier s ==> lf P x IN ke) /\
                (!x y. x IN ring_carrier s /\ y IN ke /\ g y <= &1 /\
                       (cs:C->C->bool) y = tw(P x)
                       ==> g(ring_of_num c p) * g(ring_sub c (lf P x) y)
                           <= rho)`
  (X_CHOOSE_THEN `lf:(B->C)->B->C` (LABEL_TAC "phi" o EQT_INTRO)) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `P:B->C` THEN DISCH_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `P:B->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "lift"
     (MP_TAC o SPEC `(tw:C->C->bool) o (P:B->C)` o EQT_ELIM) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `subring_generated c (OL:C->bool)` THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[] THEN
        USE_THEN "twu" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P1 P2 x. P1 IN Gam /\ P2 IN Gam /\
              (lf:(B->C)->B->C) P1 = lf P2 /\ x IN ring_carrier s
              ==> (g:C->real)(ring_of_num c p) *
                  g(ring_sub c ((P1:B->C) x) (P2 x)) <= rho`
  (LABEL_TAC "near" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((P1:B->C) x IN kf /\ g(P1 x) <= &1 /\ P1 x IN ring_carrier c) /\
      ((P2:B->C) x IN kf /\ g(P2 x) <= &1 /\ P2 x IN ring_carrier c)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "tlift" (fun th ->
      MP_TAC(SPEC `(P2:B->C) x` (EQT_ELIM th)) THEN
      MP_TAC(SPEC `(P1:B->C) x` (EQT_ELIM th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:C` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `y2:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(cs:C->C->bool)(ring_sub c y1 y2) =
      tw(ring_sub c ((P1:B->C) x) (P2 x))`
    ASSUME_TAC THENL
     [USE_THEN "csub" (MP_TAC o SPECL [`y1:C`; `y2:C`] o EQT_ELIM) THEN
      USE_THEN "tsub" (MP_TAC o
        SPECL [`(P1:B->C) x`; `(P2:B->C) x`] o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "phi" (fun th ->
      MP_TAC(SPEC `P2:B->C` (EQT_ELIM th)) THEN
      MP_TAC(SPEC `P1:B->C` (EQT_ELIM th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPECL [`x:B`; `y1:C`]))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `y2:C`] o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(lf:(B->C)->B->C) P2 x IN ring_carrier c /\
      (y1:C) IN ring_carrier c /\ (y2:C) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:C->real)(ring_of_num c p) * g(ring_sub c y1 y2) <= rho`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL_MAX THEN
      MAP_EVERY EXISTS_TAC
       [`(g:C->real)(ring_sub c ((lf:(B->C)->B->C) P2 x) y2)`;
        `(g:C->real)(ring_sub c ((lf:(B->C)->B->C) P2 x) y1)`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC(ISPECL
       [`c:C ring`; `g:C->real`;
        `ring_sub c ((lf:(B->C)->B->C) P2 x) y2:C`;
        `ring_sub c ((lf:(B->C)->B->C) P2 x) y1:C`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(y2:C) IN ring_carrier c`; `(y1:C) IN ring_carrier c`;
        `(lf:(B->C)->B->C) P2 x IN ring_carrier c`] THEN
      SPEC_TAC(`(lf:(B->C)->B->C) P2 x`,`z:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    USE_THEN "star" (MP_TAC o SPECL
     [`ring_sub c ((P1:B->C) x) (P2 x):C`; `ring_sub c y1 y2:C`] o
     EQT_ELIM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THEN
      USE_THEN "sub1" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC REAL_BALL_TRANSFER THEN
      EXISTS_TAC `(g:C->real)(ring_sub c y1 y2)` THEN
      REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P1 P2. P1 IN Gam /\ P2 IN Gam /\ (lf:(B->C)->B->C) P1 = lf P2
            ==> P1 = P2`
  (LABEL_TAC "inj" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pt" (fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `(P1:B->C) IN Gam`]
        (SPEC `P1:B->C` (EQT_ELIM th))) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `(P2:B->C) IN Gam`]
        (SPEC `P2:B->C` (EQT_ELIM th)))) THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier s
          ==> ring_sub c ((P1:B->C) x) (P2 x) IN
              ideal_generated (subring_generated c OL) {ring_pow c th N}`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `((P1:B->C) x IN kf /\ g(P1 x) <= &1 /\ P1 x IN ring_carrier c) /\
        ((P2:B->C) x IN kf /\ g(P2 x) <= &1 /\ P2 x IN ring_carrier c)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub c ((P1:B->C) x) (P2 x) IN kf /\
        g(ring_sub c ((P1:B->C) x) (P2 x)) <= &1`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN
        USE_THEN "sub1" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ball0" (MP_TAC o SPECL
       [`ring_sub c ((P1:B->C) x) (P2 x):C`; `N:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "ballN" (MATCH_MP_TAC o EQT_ELIM) THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      USE_THEN "near" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:B ring`;
      `subring_generated c (OL:C->bool)`;
      `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
      `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
      `i:B->B`; `p:num`; `th:C`; `uu:C`; `ee:num`; `N:num`;
      `P1:B->C`; `P2:B->C`]
      HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME_ALGEBRA) THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (lf:(B->C)->B->C) Gam = Gam` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `P:B->C` THEN DISCH_TAC THEN
      USE_THEN "phi" (MP_TAC o SPEC `P:B->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:B->C`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:B->C) IN IMAGE (lf:(B->C)->B->C) Gam` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B->C`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  USE_THEN "phi" (MP_TAC o SPEC `P:B->C` o EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A root of a monic relation with coefficients in the unit ball of a        *)
(* nonarchimedean absolute value lies in the unit ball.                      *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_MONIC_RELATION_BOUND = prove
 (`!(k:A ring) f n c x.
        nonarchimedean_absolute_value k f /\ ~(ring_1 k = ring_0 k) /\
        ~(n = 0) /\ x IN ring_carrier k /\
        (!i. i < n ==> c i IN ring_carrier k /\ f(c i) <= &1) /\
        ring_pow k x n =
        ring_sum k {i | i < n} (\i. ring_mul k (c i) (ring_pow k x i))
        ==> f x <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:A->real)(ring_pow k x n) <= f x pow (n - 1)` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN REWRITE_TAC[REAL_NOT_LE] THEN
  SUBGOAL_THEN `n = SUC(n - 1)`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_pow] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A point is fixed by the action of a map exactly if its values are.        *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINT_ACTION_EQ_SELF = prove
 (`!(r:A ring) (s:B ring) (w:D ring) h u t q.
        q IN hopf_points (r,s,w) (h,u)
        ==> (hopf_point_action s t q = q <=>
             !x. x IN ring_carrier s ==> t(q x) = q x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_HOPF_POINTS; IN_EXTENSIONAL; hopf_point_action] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two maps f, f' on a set into finite sets: if f' determines f, the image   *)
(* of f' has at most d elements and the image of f at least d, then f        *)
(* determines f'.                                                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_ORBIT_PAIRS_INJECTIVE = prove
 (`!(hs:A->bool) (f:A->B) (f':A->D) a a' d.
        FINITE a /\ FINITE a' /\ CARD a' <= d /\ d <= CARD(IMAGE f hs) /\
        (!t. t IN hs ==> f t IN a /\ f' t IN a') /\
        (!t t'. t IN hs /\ t' IN hs /\ f' t = f' t' ==> f t = f t')
        ==> !t t'. t IN hs /\ t' IN hs /\ f t = f t' ==> f' t = f' t'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `pr = IMAGE (\t:A. (f' t:D),(f t:B)) hs` THEN
  SUBGOAL_THEN `FINITE(pr:D#B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(a':D->bool) CROSS (a:B->bool)` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN EXPAND_TAC "pr" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE FST (pr:D#B->bool) SUBSET a' /\ IMAGE SND pr = IMAGE (f:A->B) hs`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pr" THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF; FST; SND; ETA_AX] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE FST (pr:D#B->bool)) = CARD pr` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pr" THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:D#B. x IN pr /\ y IN pr /\ SND x = SND y ==> x = y`
  MP_TAC THENL
   [MP_TAC(ISPECL [`SND:D#B->B`; `pr:D#B->bool`] CARD_IMAGE_EQ_INJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`SND:D#B->B`; `pr:D#B->bool`] CARD_IMAGE_LE) THEN
    MP_TAC(ISPECL [`IMAGE FST (pr:D#B->bool)`; `a':D->bool`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "pr" THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inertia elements of Gal(c/Q_p): they are ring homomorphisms that keep *)
(* the absolute value, and they are closed under composition and inverses.   *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_COMPOSE_INVERSE = prove
 (`!p (c:C ring) h g.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x))
        ==> (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                 ==> ring_homomorphism (c,c) t /\
                     (!x. x IN ring_carrier c
                          ==> t x IN ring_carrier c /\ g(t x) = g x) /\
                     (!x y. t x = t y ==> x = y)) /\
            I IN group_carrier(galois_group(padic_number_field p,c) h) /\
            (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c (I y) y) < &1) /\
            (!t t'. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    t' IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t' y) y) < &1)
                    ==> t o t' IN group_carrier
                                   (galois_group(padic_number_field p,c) h) /\
                        (!y. y IN ring_carrier c /\ g y <= &1
                             ==> g(ring_sub c ((t o t') y) y) < &1)) /\
            (!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1)
                 ==> ?t'. t' IN group_carrier
                                 (galois_group(padic_number_field p,c) h) /\
                          (!y. y IN ring_carrier c /\ g y <= &1
                               ==> g(ring_sub c (t' y) y) < &1) /\
                          (!x. t'(t x) = x) /\ (!x. t(t' x) = x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  POP_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(end_itlist CONJ (butlast(CONJUNCTS th))) THEN
    LABEL_TAC "ginv" (EQT_INTRO(last(CONJUNCTS th)))) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> ring_homomorphism (c,c) t /\
            (!x. x IN ring_carrier c
                 ==> t x IN ring_carrier c /\ (g:C->real)(t x) = g x) /\
            (!x y:C. t x = t y ==> x = y)`
  (LABEL_TAC "gal" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "ginv" (MP_TAC o SPECL [`t:C->C`; `x:C`] o EQT_ELIM) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [permutes]) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "gal" (ACCEPT_TAC o EQT_ELIM); ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `galois_group(padic_number_field p,(c:C ring)) h`
      GROUP_ID) THEN
    REWRITE_TAC[GALOIS_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[I_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:C->C`; `t':C->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "it" o EQT_INTRO) (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "it'" o EQT_INTRO)))) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(padic_number_field p,(c:C ring)) h`;
                     `t:C->C`; `t':C->C`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)];
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "gal" (MP_TAC o SPEC `t':C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(t':C->C) y` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "it" (MP_TAC o SPEC `(t':C->C) y` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "it'" (MP_TAC o SPEC `y:C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                   `ring_sub c ((t:C->C)((t':C->C) y)) (t' y):C`;
                   `ring_sub c ((t':C->C) y) y:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN
     `ring_add c (ring_sub c ((t:C->C)(t' y)) (t' y))
                 (ring_sub c ((t':C->C) y) y):C =
      ring_sub c (t(t' y)) y`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(y:C) IN ring_carrier c`; `(t':C->C) y IN ring_carrier c`;
        `(t:C->C)((t':C->C) y) IN ring_carrier c`] THEN
      SPEC_TAC(`(t:C->C)((t':C->C) y)`,`v:C`) THEN
      SPEC_TAC(`(t':C->C) y`,`w:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `(g:C->real)(ring_sub c ((t:C->C)((t':C->C) y)) (t' y)) < &1` THEN
    UNDISCH_TAC `(g:C->real)(ring_sub c ((t':C->C) y) y) < &1` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "it" o EQT_INTRO)) THEN
  EXISTS_TAC `inverse (t:C->C)` THEN
  SUBGOAL_THEN
   `inverse (t:C->C) IN
    group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(padic_number_field p,(c:C ring)) h`;
                   `t:C->C`] GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[el 2 (CONJUNCTS GALOIS_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C. inverse t (t x) = x) /\ (!x:C. t(inverse t x) = x)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [IN_GALOIS_GROUP] o check (fun th ->
        rand(rator(concl th)) = `t:C->C`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  USE_THEN "gal" (MP_TAC o SPEC `inverse (t:C->C)` o EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "it" (MP_TAC o SPEC `inverse (t:C->C) y` o EQT_ELIM) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_SUB THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The values of the points lie in the field generated over Q_p by finitely  *)
(* many of them (the values on a basis of the algebra).                      *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_FIELD_FINITE = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs
        ==> ?s0. FINITE s0 /\ s0 SUBSET ring_carrier c /\
                 (!x. x IN s0
                      ==> ?q y. q IN hopf_points (padic_integer_ring p,s,c)
                                      (hs,h o padic_integer_inclusion p) /\
                                y IN ring_carrier s /\ x = q y) /\
                 (!q x. q IN hopf_points (padic_integer_ring p,s,c)
                              (hs,h o padic_integer_inclusion p) /\
                        x IN ring_carrier s
                        ==> q x IN
                            ring_carrier
                             (subfield_generated c
                               (IMAGE h (ring_carrier(padic_number_field p))
                                UNION s0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] FLAT_POINTS_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `Gam = hopf_points (padic_integer_ring p,s:B ring,c:C ring)
            (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ubc") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "gval")
      (X_CHOOSE_THEN `b:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2
          (fun th -> ASSUME_TAC th THEN
                     ASSUME_TAC(REWRITE_RULE[SUBSET] th))
          ASSUME_TAC)))))))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!q y. q IN Gam /\ y IN b ==> (q:B->C) y IN ring_carrier c`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(padic_number_field p)
        ==> (h:((num->int->bool)#(num->int->bool)->bool)->C) x IN
            ring_carrier c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{(q:B->C) y | q IN Gam /\ y IN b}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\(q:B->C) (y:B). q y`; `Gam:(B->C)->bool`;
                   `\q:B->C. b:B->bool`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`q:B->C`; `y:B`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`q:B->C`; `y:B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:B->C`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?kf. kf subfield_of (c:C ring) /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> (h:((num->int->bool)#(num->int->bool)->bool)->C) x IN kf) /\
        (!q y. q IN Gam /\ y IN b ==> (q:B->C) y IN kf) /\
        ring_carrier
         (subfield_generated c
           (IMAGE h (ring_carrier(padic_number_field p)) UNION
            {(q:B->C) y | q IN Gam /\ y IN b})) = kf`
  (X_CHOOSE_THEN `kf:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)))) THENL
   [EXISTS_TAC
     `ring_carrier
       (subfield_generated c
         (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                (ring_carrier(padic_number_field p)) UNION
          {(q:B->C) y | q IN Gam /\ y IN b}))` THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION] THEN (CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC])
    THENL
     [DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`q':B->C`; `y:B`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `b:B->bool`; `x:B`] HOPF_POINTS_SPANNING_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->num->int->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `q:B->C` o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_SUBFIELD_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[] THEN
  USE_THEN "ubc" (MP_TAC o SPEC `(a:B->num->int->bool) y`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(num->int->bool)#(num->int->bool)->bool`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The orbit of an element under a set of automorphisms closed under         *)
(* composition, when it is finite: its product is fixed, and the absolute    *)
(* value of the product is the power of the common absolute value.           *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_ORBIT_PRODUCT = prove
 (`!(c:C ring) g (hs:(C->C)->bool) th a.
        absolute_value c g /\ ~(ring_1 c = ring_0 c) /\
        th IN ring_carrier c /\ FINITE a /\ I IN hs /\
        (!t t'. t IN hs /\ t' IN hs ==> t o t' IN hs) /\
        (!t. t IN hs
             ==> ring_homomorphism (c,c) t /\
                 (!x. x IN ring_carrier c
                      ==> t x IN ring_carrier c /\ g(t x) = g x) /\
                 (!x y. t x = t y ==> x = y) /\
                 t th IN a)
        ==> ?P. P IN ring_carrier c /\
                (!t. t IN hs ==> t P = P) /\
                g P = g th pow (CARD(IMAGE (\t. t th) hs)) /\
                ~(CARD(IMAGE (\t. t th) hs) = 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "comp" o EQT_INTRO) (LABEL_TAC "hh" o EQT_INTRO))))))) THEN
  ABBREV_TAC `orb = IMAGE (\t:C->C. t (th:C)) hs` THEN
  SUBGOAL_THEN `!x:C. x IN orb <=> ?t:C->C. t IN hs /\ x = t th`
  (LABEL_TAC "orb" o EQT_INTRO) THENL
   [EXPAND_TAC "orb" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C. x IN orb ==> x IN a) /\
    (!x:C. x IN orb ==> x IN ring_carrier c) /\
    (!x:C. x IN orb ==> (g:C->real) x = g th) /\
    (th:C) IN orb`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "go" o EQT_INTRO) ASSUME_TAC))) THENL
   [USE_THEN "orb" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:C` THEN
      DISCH_THEN(X_CHOOSE_THEN `t:C->C`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "hh" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `x:C` THEN
      DISCH_THEN(X_CHOOSE_THEN `t:C->C`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "hh" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `th:C` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `x:C` THEN
      DISCH_THEN(X_CHOOSE_THEN `t:C->C`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "hh" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `th:C` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      EXISTS_TAC `I:C->C` THEN ASM_REWRITE_TAC[I_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(orb:C->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `a:C->bool` THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:C->C. t IN hs ==> IMAGE t orb = orb`
  (LABEL_TAC "perm" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:C` THEN
      USE_THEN "orb" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `t':C->C`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXISTS_TAC `(t:C->C) o (t':C->C)` THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "comp" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hh" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_product c (orb:C->bool) (\x. x)` THEN
  REWRITE_TAC[RING_PRODUCT] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "hh" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`\x:C. x`; `orb:C->bool`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "perm" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL [`c:C ring`; `t:C->C`; `\x:C. x`; `orb:C->bool`]
      RING_PRODUCT_IMAGE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `\x:C. x`; `orb:C->bool`]
      ABSOLUTE_VALUE_RING_PRODUCT) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`(g:C->real) th`; `orb:C->bool`] PRODUCT_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[] THEN
    USE_THEN "go" (ACCEPT_TAC o EQT_ELIM);
    ASM_SIMP_TAC[CARD_EQ_0] THEN UNDISCH_TAC `(th:C) IN orb` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The orbit of an element th with |z0| = |th|^d under the inertia elements  *)
(* that fix z0 has at least d elements: the product of the orbit lies in the *)
(* fixed field, whose value group is generated by |z0|.                      *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_ORBIT_CARD = prove
 (`!p (c:C ring) h g k z0 th d a.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        th IN ring_carrier c /\ &0 < g th /\ g th < &1 /\
        g z0 = g th pow d /\ ~(d = 0) /\ FINITE a /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t th IN a)
        ==> d <= CARD (IMAGE (\t. t th)
                    {t | t IN group_carrier
                               (galois_group(padic_number_field p,c) h) /\
                         (!y. y IN ring_carrier c /\ g y <= &1
                              ==> g(ring_sub c (t y) y) < &1) /\
                         t z0 = z0})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gz" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "ina" o EQT_INTRO))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`]
    PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`]
    PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gal" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "iI" o EQT_INTRO)
    (CONJUNCTS_THEN2 (LABEL_TAC "comp" o EQT_INTRO) (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`]
    PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "vg" o EQT_INTRO o last o CONJUNCTS) THEN
  ABBREV_TAC
   `hs = {t:C->C | t IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1) /\
                 t z0 = z0}` THEN
  SUBGOAL_THEN
   `!t:C->C. t IN hs <=>
             t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0`
  (LABEL_TAC "hs" o EQT_INTRO) THENL
   [EXPAND_TAC "hs" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `hs:(C->C)->bool`; `th:C`;
                 `a:C->bool`] ABSOLUTE_VALUE_ORBIT_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "hs" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:C->C`; `t':C->C`] THEN DISCH_TAC THEN
      USE_THEN "comp" (MP_TAC o SPECL [`t:C->C`; `t':C->C`] o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[o_THM];
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      USE_THEN "ina" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2]))];
    ALL_TAC] THEN
  USE_THEN "hs" (fun hsth ->
    DISCH_THEN(X_CHOOSE_THEN `P:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (LABEL_TAC "fix" o EQT_INTRO o REWRITE_RULE[EQT_ELIM hsth])
       (CONJUNCTS_THEN2 (LABEL_TAC "gP" o EQT_INTRO) ASSUME_TAC))))) THEN
  ABBREV_TAC `m = CARD(IMAGE (\t:C->C. t (th:C)) hs)` THEN
  SUBGOAL_THEN `&0 < (g:C->real) P` ASSUME_TAC THENL
   [USE_THEN "gP" (SUBST1_TAC o EQT_ELIM) THEN ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < (g:C->real)(ring_0 c)` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL];
    ALL_TAC] THEN
  USE_THEN "vg" (MP_TAC o SPEC `P:C` o EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` MP_TAC) THEN
  USE_THEN "gP" (SUBST1_TAC o EQT_ELIM) THEN
  USE_THEN "gz" (SUBST1_TAC o EQT_ELIM) THEN
  REWRITE_TAC[GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN
  ASM_SIMP_TAC[REAL_ZPOW_INJ_GEN] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (fun th -> MP_TAC th THEN UNDISCH_TAC `(g:C->real) th < &1` THEN
              REAL_ARITH_TAC)
   ASSUME_TAC) THEN
  SUBGOAL_THEN `d divides m` MP_TAC THENL
   [REWRITE_TAC[num_divides; int_divides] THEN EXISTS_TAC `n:int` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of the unit ball fixed by a family of Galois automorphisms   *)
(* form a subring; inclusions of subrings; a sum with one nonzero            *)
(* coefficient.                                                              *)
(* ------------------------------------------------------------------------- *)

let GALOIS_FIXED_UNIT_BALL_SUBRING = prove
 (`!(k:A ring) (l:B ring) h g Q.
        field l /\ nonarchimedean_absolute_value l g /\
        ring_homomorphism (k,l) h
        ==> {x | x IN ring_carrier l /\ g x <= &1 /\
                 !t. t IN group_carrier(galois_group(k,l) h) /\ Q t
                     ==> t x = x}
            subring_of l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:(B->B)->bool`]
    GALOIS_FIXED_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `ke = {x:B | x IN ring_carrier l /\
               !t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\ Q t
                   ==> t x = x}` THEN
  MP_TAC(ISPECL [`l:B ring`; `g:B->real`; `ke:B->bool`; `&1`;
                 `{x:B | x IN ke /\ g x <= &1}`;
                 `{x:B | x IN ke /\ g x <= &1}`]
    NONARCHIMEDEAN_BALL_QUOTIENT) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EXPAND_TAC "ke" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  GEN_TAC THEN CONV_TAC TAUT);;

let RING_HOMOMORPHISM_SUBRING_INCLUSION = prove
 (`!(r:A ring) s s'.
        s subring_of r /\ s' subring_of r /\ s SUBSET s'
        ==> ring_homomorphism
              (subring_generated r s,subring_generated r s') I`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID]);;

let RING_SUM_FIRST_COEFFICIENT = prove
 (`!(r:A ring) k a y.
        ~(k = 0) /\ a IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sum r {j | j < k}
              (\j. ring_mul r (if j = 0 then a else ring_0 r)
                              (ring_pow r y j)) = a`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {j | j < k} (\j. if j = 0 then (a:A) else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_RID; RING_MUL_LZERO; RING_POW];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The twist on the integers Om of the tame field: for a subfield E of c     *)
(* that contains them and a radius rho >= |p| |eta|, a ring homomorphism of  *)
(* Om into the integers of E modulo the ball of radius rho that is the       *)
(* identity on Ou and sends z0 to z0 (1 + eta).                              *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_TWIST_HOMOMORPHISM = prove
 (`!p (c:C ring) h g k z0 et Ou Om ke rho OE JE.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        et IN ring_carrier c /\ g et <= &1 /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t et = et) /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        Om = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x} /\
        ke subfield_of c /\ Om SUBSET ke /\
        &0 < rho /\ rho <= &1 /\ g(ring_of_num c p) * g et <= rho /\
        OE = {x | x IN ke /\ g x <= &1} /\ JE = {x | x IN ke /\ g x <= rho}
        ==> ?tw0. ring_homomorphism
                    (subring_generated c Om,
                     quotient_ring (subring_generated c OE) JE) tw0 /\
                  (!w. w IN Ou
                       ==> tw0 w = ring_coset (subring_generated c OE) JE w) /\
                  tw0 z0 =
                  ring_coset (subring_generated c OE) JE
                    (ring_mul c z0 (ring_add c (ring_1 c) et))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "feta" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   ASSUME_TAC))))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP REAL_LT_IMP_LE (el 2 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `Ou:C->bool`; `Om:C->bool`]
    PADIC_TAME_INTEGERS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ke:C->bool`; `rho:real`;
                 `OE:C->bool`; `JE:C->bool`]
    NONARCHIMEDEAN_BALL_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ceq" o EQT_INTRO))) THEN
  SUBGOAL_THEN `(Ou:C->bool) subring_of c /\ (Om:C->bool) subring_of c`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC GALOIS_FIXED_UNIT_BALL_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Ou ==> x IN Om` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "fx"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "fx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z0:C) IN Om /\ (et:C) IN Om` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Om ==> x IN ring_carrier c /\ g x <= &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Om ==> x IN OE` ASSUME_TAC THENL
   [UNDISCH_TAC `(Om:C->bool) SUBSET ke` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      POP_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:C->bool`))) THEN
  SUBGOAL_THEN
   `ring_1 c IN Om /\ ring_add c (ring_1 c) (et:C) IN Om /\
    ring_mul c z0 (ring_add c (ring_1 c) et) IN Om /\
    ring_of_num c p IN Ou /\ ring_0 c IN Ou /\ ring_of_num c p IN Om`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `(a /\ d /\ e /\ f) /\ (a ==> b) /\ (b ==> c)
      ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_1; IN_SUBRING_NUM; IN_SUBRING_0]; ALL_TAC] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)
     (ring_sub c (ring_pow c (ring_mul c z0 (ring_add c (ring_1 c) et)) k)
                 (ring_of_num c p)) <= rho`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(z0:C) IN ring_carrier c /\
      ring_add c (ring_1 c) (et:C) IN ring_carrier c /\
      ring_of_num c p IN ring_carrier c /\
      ring_pow c (ring_add c (ring_1 c) (et:C)) k IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_OF_NUM; RING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    SUBGOAL_THEN
     `ring_sub c (ring_mul c (ring_of_num c p)
                             (ring_pow c (ring_add c (ring_1 c) et) k))
                 (ring_of_num c p):C =
      ring_mul c (ring_of_num c p)
                 (ring_sub c (ring_pow c (ring_add c (ring_1 c) et) k)
                             (ring_1 c))`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`ring_of_num c p IN ring_carrier (c:C ring)`;
        `ring_pow c (ring_add c (ring_1 c) (et:C)) k IN ring_carrier c`] THEN
      SPEC_TAC(`ring_pow c (ring_add c (ring_1 c) (et:C)) k`,`w:C`) THEN
      SPEC_TAC(`ring_of_num (c:C ring) p`,`v:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_1] THEN
    TRANS_TAC REAL_LE_TRANS `(g:C->real)(ring_of_num c p) * g(et:C)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ONE_ADD_POW_SUB_ONE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `zt:C = ring_mul c z0 (ring_add c (ring_1 c) et)` THEN
  ABBREV_TAC `Q = quotient_ring (subring_generated c (OE:C->bool)) JE` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated c (OE:C->bool)) JE` THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c (OE:C->bool)) = OE /\
    ring_carrier(subring_generated c (Om:C->bool)) = Om /\
    ring_carrier(subring_generated c (Ou:C->bool)) = Ou`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (OE:C->bool),Q) (cs:C->C->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "cs"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Ou:C->bool) SUBSET Om /\ Om SUBSET OE /\ Ou SUBSET OE`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated c (Ou:C->bool),subring_generated c Om) I /\
    ring_homomorphism (subring_generated c (Ou:C->bool),Q) (cs:C->C->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_INCLUSION THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(cs:C->C->bool) = cs o (I:C->C)` SUBST1_TAC THENL
       [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated c (OE:C->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_INCLUSION THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow c (z0:C) 0 = ring_of_num c p` THEN
    REWRITE_TAC[RING_POW_0] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zt:C) IN OE /\ ring_of_num c p IN OE /\ ring_pow c zt k IN OE`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_NUM; IN_SUBRING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(cs:C->C->bool) zt IN ring_carrier Q /\
    cs(ring_of_num c p) IN ring_carrier Q /\
    cs(ring_0 c) = ring_0 Q /\
    ring_pow Q (cs zt) k = cs(ring_of_num c p)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated c (OE:C->bool)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated c (OE:C->bool)` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`; `Q:(C->bool)ring`;
                     `cs:C->C->bool`] RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`; `Q:(C->bool)ring`;
                     `cs:C->C->bool`] RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      DISCH_THEN(MP_TAC o SPECL [`zt:C`; `k:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "ceq" (MP_TAC o SPECL
       [`ring_pow c (zt:C) k`; `ring_of_num c p:C`] o EQT_ELIM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated c (Ou:C->bool)`; `subring_generated c (Om:C->bool)`;
    `Q:(C->bool)ring`; `I:C->C`; `cs:C->C->bool`; `z0:C`; `k:num`;
    `\j:num. if j = 0 then ring_of_num c p else ring_0 (c:C ring)`;
    `(cs:C->C->bool) zt`] FREE_BASIS_POWERS_ALGEBRA_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED;
              I_THM; algebra_homomorphism] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`; `k:num`;
                     `ring_of_num c p:C`; `z0:C`]
        RING_SUM_FIRST_COEFFICIENT) THEN
      REWRITE_TAC[RING_POW_SUBRING_GENERATED;
                  CONJUNCT2 SUBRING_GENERATED] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      SUBGOAL_THEN
       `!j:num. (cs:C->C->bool)
                  (if j = 0 then ring_of_num c p else ring_0 c) =
                if j = 0 then cs(ring_of_num c p) else ring_0 Q`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Q:(C->bool)ring`; `k:num`;
                     `(cs:C->C->bool)(ring_of_num c p)`;
                     `(cs:C->C->bool) zt`] RING_SUM_FIRST_COEFFICIENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `tw0:C->C->bool` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Ring homomorphisms and sums of powers: the image of sum_j a_j x^j, the    *)
(* same on a subring, the restriction to a smaller subring, and the image of *)
(* a root of a monic relation whose coefficients are fixed.                  *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUM_MUL_POW = prove
 (`!(r:A ring) (r':B ring) f n a x.
        ring_homomorphism (r,r') f /\ x IN ring_carrier r /\
        (!j. j < n ==> a j IN ring_carrier r)
        ==> f(ring_sum r {j | j < n}
                (\j. ring_mul r (a j) (ring_pow r x j))) =
            ring_sum r' {j | j < n}
              (\j. ring_mul r' (f(a j)) (ring_pow r' (f x) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\j:num. ring_mul r ((a:num->A) j) (ring_pow r x j)`;
                 `{j:num | j < n}`]
    (MATCH_MP RING_HOMOMORPHISM_SUM
      (ASSUME `ring_homomorphism (r,r') (f:A->B)`))) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_POW]);;

let SUBRING_HOMOMORPHISM_SUM_MUL_POW = prove
 (`!(c:A ring) (r':B ring) s f n a x.
        s subring_of c /\ ring_homomorphism (subring_generated c s,r') f /\
        x IN s /\ (!j. j < n ==> a j IN s)
        ==> f(ring_sum c {j | j < n}
                (\j. ring_mul c (a j) (ring_pow c x j))) =
            ring_sum r' {j | j < n}
              (\j. ring_mul r' (f(a j)) (ring_pow r' (f x) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated c (s:A->bool)`; `r':B ring`; `f:A->B`;
                 `n:num`; `a:num->A`; `x:A`]
    RING_HOMOMORPHISM_SUM_MUL_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_EQ THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW]);;

let RING_HOMOMORPHISM_SUBRING_RESTRICT = prove
 (`!(c:A ring) (r':B ring) s s' f.
        s subring_of c /\ s' subring_of c /\ s SUBSET s' /\
        ring_homomorphism (subring_generated c s',r') f
        ==> ring_homomorphism (subring_generated c s,r') f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->B) = f o (I:A->A)` SUBST1_TAC THENL
   [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `subring_generated c (s':A->bool)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_INCLUSION THEN ASM_REWRITE_TAC[]);;

let RING_MONIC_RELATION_ROOT_IMAGE = prove
 (`!(r:A ring) f n b x.
        ring_homomorphism (r,r) f /\ x IN ring_carrier r /\
        (!j. j < n ==> b j IN ring_carrier r /\ f(b j) = b j) /\
        ring_pow r x n =
        ring_sum r {j | j < n} (\j. ring_mul r (b j) (ring_pow r x j))
        ==> f x IN ring_carrier r /\
            ring_pow r (f x) n =
            ring_sum r {j | j < n}
              (\j. ring_mul r (b j) (ring_pow r (f x) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `f:A->A`; `n:num`; `b:num->A`;
                 `x:A`] RING_HOMOMORPHISM_SUM_MUL_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `f:A->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist on a ring Os of integers that is free over Om on the powers of  *)
(* an element th, th^dg = sum_j b_j th^j: twisting the coefficients b_j to   *)
(* b'_j and taking a root th' of the twisted relation, the twist of Om       *)
(* extends to Os with th going to th', into the integers modulo the ball of  *)
(* any subfield E of c that contains Om and th'.                             *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_TWIST_EXTENSION = prove
 (`!p (c:C ring) h g k z0 et Ou Om Os th dg.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        et IN ring_carrier c /\ g et <= &1 /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t et = et) /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        Om = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x} /\
        Os subring_of c /\ Om SUBSET Os /\ th IN Os /\ ~(dg = 0) /\
        free_basis (subring_generated c Om,subring_generated c Os) I dg
                   (\j. ring_pow c th j)
        ==> ?b b' th'.
              (!j. j < dg ==> b j IN Om /\ b' j IN Om) /\
              ring_pow c th dg =
              ring_sum c {j | j < dg}
                (\j. ring_mul c (b j) (ring_pow c th j)) /\
              th' IN ring_carrier c /\ g th' <= &1 /\
              ring_pow c th' dg =
              ring_sum c {j | j < dg}
                (\j. ring_mul c (b' j) (ring_pow c th' j)) /\
              !ke rho OE JE.
                ke subfield_of c /\ Om SUBSET ke /\ th' IN ke /\
                &0 < rho /\ rho <= &1 /\
                g(ring_of_num c p) * g et <= rho /\
                OE = {x | x IN ke /\ g x <= &1} /\
                JE = {x | x IN ke /\ g x <= rho}
                ==> ?tw. ring_homomorphism
                           (subring_generated c Os,
                            quotient_ring (subring_generated c OE) JE) tw /\
                         (!w. w IN Ou
                              ==> tw w =
                                  ring_coset (subring_generated c OE) JE w) /\
                         tw z0 =
                         ring_coset (subring_generated c OE) JE
                           (ring_mul c z0 (ring_add c (ring_1 c) et)) /\
                         tw th = ring_coset (subring_generated c OE) JE th'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "feta" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "ouq" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "omq" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   ASSUME_TAC))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP REAL_LT_IMP_LE (el 2 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `Ou:C->bool`; `Om:C->bool`]
    PADIC_TAME_INTEGERS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "exp" o EQT_INTRO o CONJUNCT1) THEN
  SUBGOAL_THEN `(Ou:C->bool) subring_of c /\ (Om:C->bool) subring_of c`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    USE_THEN "omq" (SUBST1_TAC o EQT_ELIM) THEN CONJ_TAC THEN
    MATCH_MP_TAC GALOIS_FIXED_UNIT_BALL_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Ou ==> x IN Om` ASSUME_TAC THENL
   [USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    USE_THEN "omq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "fx"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "fx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z0:C) IN Om /\ (et:C) IN Om` STRIP_ASSUME_TAC THENL
   [USE_THEN "omq" (SUBST1_TAC o EQT_ELIM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Om ==> x IN ring_carrier c /\ g x <= &1`
  ASSUME_TAC THENL
   [USE_THEN "omq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 c IN Om /\ ring_add c (ring_1 c) (et:C) IN Om /\
    ring_mul c z0 (ring_add c (ring_1 c) et) IN Om`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (b ==> c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c (Os:C->bool)) = Os /\
    ring_carrier(subring_generated c (Om:C->bool)) = Om`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Om ==> x IN Os` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `ring_pow c (th:C) dg` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "relOs" o EQT_INTRO))) THEN
  SUBGOAL_THEN
   `ring_pow c (th:C) dg =
    ring_sum c {i | i < dg} (\i. ring_mul c (b i) (ring_pow c th i))`
  (LABEL_TAC "relc" o EQT_INTRO) THENL
   [USE_THEN "relOs" (SUBST1_TAC o EQT_ELIM) THEN
    MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_EQ THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?W:num->num->C.
      !j. j < dg
          ==> (!l. l < k ==> W j l IN Ou) /\
              b j = ring_sum c {l | l < k}
                      (\l. ring_mul c (W j l) (ring_pow c z0 l))`
  (X_CHOOSE_THEN `W:num->num->C` (LABEL_TAC "W" o EQT_INTRO)) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "exp" (MP_TAC o SPEC `(b:num->C) j` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j l. j < dg /\ l < k ==> (W:num->num->C) j l IN Ou) /\
    (!j l. j < dg /\ l < k ==> (W:num->num->C) j l IN Om)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "W" (MP_TAC o SPEC `j:num` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b':num->C.
      !j. b' j = ring_sum c {l | l < k}
                   (\l. ring_mul c ((W:num->num->C) j l)
                          (ring_pow c
                            (ring_mul c z0 (ring_add c (ring_1 c) et)) l))`
  (X_CHOOSE_THEN `b':num->C` (LABEL_TAC "b'" o EQT_INTRO)) THENL
   [EXISTS_TAC
     `\j:num. ring_sum c {l | l < k}
                (\l. ring_mul c ((W:num->num->C) j l)
                       (ring_pow c
                         (ring_mul c z0 (ring_add c (ring_1 c) et)) l))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < dg ==> (b':num->C) j IN Om` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "b'" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `dg:num`; `b':num->C`]
    ALGEBRAICALLY_CLOSED_FIELD_MONIC_RELATION_ROOT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th':C` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "rel'" o EQT_INTRO))) THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `dg:num`; `b':num->C`; `th':C`]
    NONARCHIMEDEAN_MONIC_RELATION_BOUND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:num->C`; `b':num->C`; `th':C`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`ke:C->bool`; `rho:real`; `OE:C->bool`; `JE:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[SUBSET] th))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "oeq" o EQT_INTRO)
       (LABEL_TAC "jeq" o EQT_INTRO)))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `et:C`; `Ou:C->bool`;
                 `Om:C->bool`; `ke:C->bool`; `rho:real`; `OE:C->bool`;
                 `JE:C->bool`] PADIC_TAME_TWIST_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw0:C->C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tw0u" o EQT_INTRO) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ke:C->bool`; `rho:real`;
                 `OE:C->bool`; `JE:C->bool`]
    NONARCHIMEDEAN_BALL_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN `(!x:C. x IN Om ==> x IN OE) /\ (th':C) IN OE`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "oeq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_ring (subring_generated c (OE:C->bool)) JE` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated c (OE:C->bool)) JE` THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (OE:C->bool)) = OE`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (OE:C->bool),Q) (cs:C->C->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "cs"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated c (Om:C->bool),subring_generated c Os) I /\
    (cs:C->C->bool) th' IN ring_carrier Q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_INCLUSION THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated c (OE:C->bool)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < dg ==> (tw0:C->C->bool)(b j) = cs((b':num->C) j)`
  (LABEL_TAC "K1" o EQT_INTRO) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "W" (MP_TAC o SPEC `j:num` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "b'" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    MP_TAC(ISPECL [`c:C ring`; `Q:(C->bool)ring`; `Om:C->bool`;
                   `tw0:C->C->bool`; `k:num`; `(W:num->num->C) j`; `z0:C`]
      SUBRING_HOMOMORPHISM_SUM_MUL_POW) THEN
    MP_TAC(ISPECL [`c:C ring`; `Q:(C->bool)ring`; `OE:C->bool`;
                   `cs:C->C->bool`; `k:num`; `(W:num->num->C) j`;
                   `ring_mul c z0 (ring_add c (ring_1 c) et):C`]
      SUBRING_HOMOMORPHISM_SUM_MUL_POW) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2])) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "tw0u" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow Q ((cs:C->C->bool) th') dg =
    ring_sum Q {j | j < dg}
      (\j. ring_mul Q ((tw0:C->C->bool)(b j)) (ring_pow Q (cs th') j))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (OE:C->bool)`; `Q:(C->bool)ring`;
                   `cs:C->C->bool`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPECL [`th':C`; `dg:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "rel'" (SUBST1_TAC o EQT_ELIM) THEN
    MP_TAC(ISPECL [`c:C ring`; `Q:(C->bool)ring`; `OE:C->bool`;
                   `cs:C->C->bool`; `dg:num`; `b':num->C`; `th':C`]
      SUBRING_HOMOMORPHISM_SUM_MUL_POW) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "K1" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated c (Om:C->bool)`; `subring_generated c (Os:C->bool)`;
    `Q:(C->bool)ring`; `I:C->C`; `tw0:C->C->bool`; `th:C`; `dg:num`;
    `b:num->C`; `(cs:C->C->bool) th'`]
    FREE_BASIS_POWERS_ALGEBRA_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED;
              I_THM; algebra_homomorphism] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:C->C->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tw:C->C->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:C) IN Om` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "tw0u" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two nonnegative reals each of which is the other times a factor at most 1 *)
(* are equal.                                                                *)
(* ------------------------------------------------------------------------- *)

let REAL_EQ_MUTUAL_SCALING = prove
 (`!a b v w. &0 <= a /\ &0 <= b /\ v <= &1 /\ w <= &1 /\
             b = a * w /\ a = b * v
             ==> a = b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b * v <= b * &1 /\ a * w <= a * &1` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The twist on the integers On of the field N of the points over the tame   *)
(* field: a ring homomorphism of On into On modulo the ball of radius        *)
(* |p| |eta| that is the identity on Ou and sends z0 to z0 (1 + eta). The    *)
(* twisted uniformizer generates a field in which the points have their      *)
(* values (Fontaine's property); comparing the orbits of the two             *)
(* uniformizers under the inertia elements that fix z0, that field is N.     *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_TWIST_HOMOMORPHISM = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i k z0 et Ou On.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        et IN ring_carrier c /\ ~(et = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t et = et) /\
        g et pow (p - 1) < g(ring_of_num c p) /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        On = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0 /\
                      (!q. q IN hopf_points (padic_integer_ring p,s,c)
                                 (hs,h o padic_integer_inclusion p)
                           ==> hopf_point_action s t q = q)
                      ==> t x = x}
        ==> ?tw. ring_homomorphism
                   (subring_generated c On,
                    quotient_ring (subring_generated c On)
                     {x | x IN On /\
                          g x <= g(ring_of_num c p) * g et}) tw /\
                  (!w. w IN Ou
                       ==> tw w =
                           ring_coset (subring_generated c On)
                            {x | x IN On /\
                                 g x <= g(ring_of_num c p) * g et} w) /\
                  tw z0 =
                  ring_coset (subring_generated c On)
                   {x | x IN On /\ g x <= g(ring_of_num c p) * g et}
                   (ring_mul c z0 (ring_add c (ring_1 c) et))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "feta" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ouq" o EQT_INTRO)
   (LABEL_TAC "onq" o EQT_INTRO))))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `&0 < (g:C->real) et /\ g et <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`p - 1`; `(g:C->real) et`] REAL_POW_LE_1) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (g:C->real)(ring_of_num c p) * g(et:C) /\
    (g:C->real)(ring_of_num c p) * g(et:C) <= &1 /\
    ((g:C->real)(ring_of_num c p) * g(et:C)) pow (p - 1) <
    g(ring_of_num c p) pow p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_POW_MUL] THEN
      SUBGOAL_THEN `p = SUC(p - 1)`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_pow] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT]];
    ALL_TAC] THEN
  ABBREV_TAC `rho = (g:C->real)(ring_of_num c p) * g(et:C)` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gal" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "iI" o EQT_INTRO)
    (CONJUNCTS_THEN2 (LABEL_TAC "comp" o EQT_INTRO)
      (LABEL_TAC "inv" o EQT_INTRO))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] FLAT_POINTS_FIELD_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Gam = hopf_points (padic_integer_ring p,s:B ring,c:C ring)
            (hs:(num->int->bool)->B,
             (h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p)` THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[SUBSET] th))
     (CONJUNCTS_THEN2 (LABEL_TAC "s0v" o EQT_INTRO)
       (LABEL_TAC "pv" o EQT_INTRO))))) THEN
  SUBGOAL_THEN
   `!t q. q IN Gam
          ==> (hopf_point_action (s:B ring) (t:C->C) q = q <=>
               !x. x IN ring_carrier s ==> t(q x) = q x)`
  (LABEL_TAC "pfix" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
      `hs:(num->int->bool)->B`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`; `t:C->C`; `q:B->C`]
      HOPF_POINT_ACTION_EQ_SELF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN s0 ==> t y = y)
        ==> !q x. q IN Gam /\ x IN ring_carrier s ==> t((q:B->C) x) = q x`
  (LABEL_TAC "H3" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`q:B->C`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `t:C->C`; `s0:C->bool`; `(q:B->C) x`]
      GALOIS_GROUP_FIXES_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pv" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> ((!q. q IN Gam ==> hopf_point_action (s:B ring) t (q:B->C) = q) <=>
             (!y. y IN s0 ==> t y = y))`
  (LABEL_TAC "fp" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "s0v" (MP_TAC o SPEC `y:C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:B->C` (X_CHOOSE_THEN `x:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          SUBST1_TAC)))) THEN
      USE_THEN "pfix" (MP_TAC o SPECL [`t:C->C`; `q:B->C`] o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:B->C` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `hopf_point_action:B ring->(C->C)->(B->C)->B->C`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
      USE_THEN "pfix" (MP_TAC o SPECL [`t:C->C`; `q:B->C`] o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "H3" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `On =
    {x:C | x IN ring_carrier c /\ g x <= &1 /\
         !t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!y. y IN s0 ==> t y = y)
             ==> t x = x}`
  SUBST_ALL_TAC THENL
   [USE_THEN "onq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT
     `(a ==> (d <=> e))
      ==> ((a /\ b /\ c /\ d ==> r) <=> (a /\ b /\ c /\ e ==> r))`) THEN
    USE_THEN "fp" (ACCEPT_TAC o SPEC `t:C->C` o EQT_ELIM);
    ALL_TAC] THEN
  REMOVE_THEN "onq" (K ALL_TAC) THEN
  ABBREV_TAC
   `Os =
    {x:C | x IN ring_carrier c /\ g x <= &1 /\
         !t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!y. y IN s0 ==> t y = y)
             ==> t x = x}` THEN
  ABBREV_TAC
   `Om = {x:C | x IN ring_carrier c /\ g x <= &1 /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t x = x}` THEN
  SUBGOAL_THEN
   `(!x:C. x IN Os <=>
           x IN ring_carrier c /\ g x <= &1 /\
           !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\
               (!y. y IN s0 ==> t y = y)
               ==> t x = x) /\
    (!x:C. x IN Om <=>
           x IN ring_carrier c /\ g x <= &1 /\
           !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0
               ==> t x = x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "os" o EQT_INTRO)
                   (LABEL_TAC "om" o EQT_INTRO)) THENL
   [MAP_EVERY EXPAND_TAC ["Os"; "Om"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `Ou:C->bool`; `Om:C->bool`]
    PADIC_TAME_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `s0:C->bool`; `Om:C->bool`;
                 `Os:C->bool`] PADIC_TAME_LEVEL_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `th:C` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        (LABEL_TAC "res" o EQT_INTRO) (K ALL_TAC)))))))))) THEN
  MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`;
                 `subring_generated c (Os:C->bool)`; `I:C->C`; `z0:C`;
                 `th:C`] DVR_UNIFORMIZER_POWERS_FREE_BASIS_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[I_THM; RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `dg:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "assoc") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c (Os:C->bool)) = Os /\
    (!x:C. x IN Os ==> x IN ring_carrier c /\ g x <= &1) /\
    (!x:C. x IN Om ==> x IN ring_carrier c /\ g x <= &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
      USE_THEN "os" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      USE_THEN "om" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z0 = g th pow dg /\ &0 < g th`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    USE_THEN "assoc" (MP_TAC o REWRITE_RULE
     [ring_associates; ring_divides; CONJUNCT2 SUBRING_GENERATED;
      ASSUME `ring_carrier(subring_generated c (Os:C->bool)) = Os`]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2 o CONJUNCT2)
                               (MP_TAC o CONJUNCT2 o CONJUNCT2)) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:C` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "e1" o EQT_INTRO o AP_TERM `g:C->real`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:C` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "e2" o EQT_INTRO o AP_TERM `g:C->real`))) THEN
    SUBGOAL_THEN
     `(z0:C) IN ring_carrier c /\ (th:C) IN ring_carrier c /\
      (v:C) IN ring_carrier c /\ (w:C) IN ring_carrier c /\
      g v <= &1 /\ g w <= &1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_EQ_MUTUAL_SCALING THEN
    MAP_EVERY EXISTS_TAC [`(g:C->real) v`; `(g:C->real) w`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REMOVE_THEN "e2" (MP_TAC o EQT_ELIM) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW];
      REMOVE_THEN "e1" (MP_TAC o EQT_ELIM) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        (!y. y IN s0 ==> t y = y)
        ==> t (th:C) = th`
  (LABEL_TAC "thfix" o EQT_INTRO) THENL
   [UNDISCH_TAC `(th:C) IN Os` THEN
    USE_THEN "os" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `et:C`; `Ou:C->bool`;
                 `Om:C->bool`; `Os:C->bool`; `th:C`; `dg:num`]
    PADIC_TAME_TWIST_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->C` (X_CHOOSE_THEN `b':num->C`
   (X_CHOOSE_THEN `th':C` (CONJUNCTS_THEN2 (LABEL_TAC "bb")
    (CONJUNCTS_THEN2 (LABEL_TAC "relc" o EQT_INTRO)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "rel'" o EQT_INTRO)
        (LABEL_TAC "ext" o EQT_INTRO))))))))) THEN
  MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `\t:C->C. (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                               ==> g(ring_sub c (t y) y) < &1) /\
                          t z0 = z0 /\ t (th':C) = th'`]
    GALOIS_FIXED_SUBFIELD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `E' = {x:C | x IN ring_carrier c /\
               !t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0 /\ t (th':C) = th'
                   ==> t x = x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:C. x IN E' <=>
          x IN ring_carrier c /\
          !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1) /\
              t z0 = z0 /\ t (th':C) = th'
              ==> t x = x`
  (LABEL_TAC "e'" o EQT_INTRO) THENL
   [EXPAND_TAC "E'" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(Om:C->bool) SUBSET E' /\ (th':C) IN E'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN
    USE_THEN "e'" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    USE_THEN "om" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "fx"))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "fx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ext" (MP_TAC o SPECL
   [`E':C->bool`; `rho:real`; `{x:C | x IN E' /\ g x <= &1}`;
    `{x:C | x IN E' /\ (g:C->real) x <= rho}`] o EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:C->C->bool` (CONJUNCTS_THEN2
   (LABEL_TAC "twh") (CONJUNCTS_THEN2 (LABEL_TAC "twu" o EQT_INTRO)
     (CONJUNCTS_THEN2 (LABEL_TAC "twz") (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
           (subfield_generated c
             (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                    (ring_carrier(padic_number_field p)) UNION
              {(q:B->C) x | q IN Gam /\ x IN ring_carrier s}))
        ==> x IN ring_carrier c /\
            !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!y. y IN s0 ==> t y = y)
                ==> t x = x`
  (LABEL_TAC "lffix" o EQT_INTRO) THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
        (ISPEC `c:C ring` RING_CARRIER_SUBFIELD_GENERATED_SUBSET)));
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `t:C->C`;
                     `{(q:B->C) x | q IN Gam /\ x IN ring_carrier s}`;
                     `x:C`] GALOIS_GROUP_FIXES_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "H3" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
           (subfield_generated c
             (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                    (ring_carrier(padic_number_field p)) UNION
              {(q:B->C) x | q IN Gam /\ x IN ring_carrier s}))
    subfield_of c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC
   `Lf = ring_carrier
           (subfield_generated c
             (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                    (ring_carrier(padic_number_field p)) UNION
              {(q:B->C) x | q IN Gam /\ x IN ring_carrier s}))` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `E':C->bool`; `rho:real`; `tw:C->C->bool`]
    FLAT_POINTS_FONTAINE_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_RESTRICT THEN
    EXISTS_TAC `Os:C->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `Lf:C->bool`; `&1`;
                     `{x:C | x IN Lf /\ g x <= &1}`;
                     `{x:C | x IN Lf /\ g x <= &1}`]
        NONARCHIMEDEAN_BALL_QUOTIENT) THEN
      ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
      STRIP_TAC THEN
      USE_THEN "lffix" (MP_TAC o SPEC `x:C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xf")) THEN
      USE_THEN "os" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "xf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\ t (th':C) = th'
        ==> !y. y IN s0 ==> t y = y`
  (LABEL_TAC "key1" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN X_GEN_TAC `y:C` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN E'` ASSUME_TAC THENL
     [UNDISCH_TAC `(Lf:C->bool) SUBSET E'` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "Lf" THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
      USE_THEN "s0v" (MP_TAC o SPEC `y:C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "e'" (MP_TAC o SPEC `y:C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t j. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
          (!y. y IN ring_carrier c /\ g y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          t z0 = z0 /\
          j < dg
          ==> (b:num->C) j IN ring_carrier c /\ t (b j) = b j /\
              (b':num->C) j IN ring_carrier c /\ t (b' j) = b' j`
  (LABEL_TAC "bfix" o EQT_INTRO) THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "bb" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "om" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `dg:num`; `b:num->C`]
    INTEGRAL_DOMAIN_MONIC_RELATION_ROOTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ABBREV_TAC
   `rs = {x:C | x IN ring_carrier c /\
               ring_pow c x dg =
               ring_sum c {i | i < dg}
                 (\i. ring_mul c (b i) (ring_pow c x i))}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `dg:num`; `b':num->C`]
    INTEGRAL_DOMAIN_MONIC_RELATION_ROOTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ABBREV_TAC
   `rs' = {x:C | x IN ring_carrier c /\
                ring_pow c x dg =
                ring_sum c {i | i < dg}
                  (\i. ring_mul c (b' i) (ring_pow c x i))}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> t (th:C) IN rs /\ t (th':C) IN rs'`
  (LABEL_TAC "orbA" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MAP_EVERY EXPAND_TAC ["rs"; "rs'"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MONIC_RELATION_ROOT_IMAGE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "bfix" (MP_TAC o SPECL [`t:C->C`; `j:num`] o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `th:C`; `dg:num`; `rs:C->bool`]
    PADIC_TAME_ORBIT_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "orbA" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `hz = {t:C->C | t IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!t:C->C. t IN hz <=>
             t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0`
  (LABEL_TAC "hz" o EQT_INTRO) THENL
   [EXPAND_TAC "hz" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`hz:(C->C)->bool`; `\t:C->C. t (th:C)`;
                 `\t:C->C. t (th':C)`; `rs:C->bool`; `rs':C->bool`; `dg:num`]
    FINITE_ORBIT_PAIRS_INJECTIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "hz" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN CONJ_TAC THENL
     [USE_THEN "orbA" (ACCEPT_TAC o EQT_ELIM); ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `t':C->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
    USE_THEN "inv" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ti:C->C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (LABEL_TAC "l1" o EQT_INTRO) (LABEL_TAC "l2" o EQT_INTRO))))) THEN
    USE_THEN "comp" (MP_TAC o SPECL [`ti:C->C`; `t':C->C`] o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(ti:C->C) z0 = z0 /\ ti ((t':C->C) th') = th'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "l1" (MP_TAC o SPEC `z0:C` o EQT_ELIM) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "l1" (MP_TAC o SPEC `th':C` o EQT_ELIM) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "key1" (MP_TAC o SPEC `(ti:C->C) o (t':C->C)` o EQT_ELIM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    USE_THEN "thfix" (MP_TAC o SPEC `(ti:C->C) o (t':C->C)` o EQT_ELIM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `t:C->C`) THEN
    USE_THEN "l2" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    DISCH_THEN(LABEL_TAC "key2" o EQT_INTRO)] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        (!y. y IN s0 ==> t y = y)
        ==> t (th':C) = th'`
  (LABEL_TAC "key3" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "key2" (MP_TAC o SPECL [`t:C->C`; `I:C->C`] o EQT_ELIM) THEN
    USE_THEN "hz" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_THM] THEN
      USE_THEN "thfix" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[I_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> (t (th':C) = th' <=> (!y. y IN s0 ==> t y = y))`
  (LABEL_TAC "fixeq" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [USE_THEN "key1" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      USE_THEN "key3" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C.
      (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
           (!y. y IN ring_carrier c /\ g y <= &1
                ==> g(ring_sub c (t y) y) < &1) /\
           t z0 = z0 /\ t (th':C) = th'
           ==> t x = x) <=>
      (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
           (!y. y IN ring_carrier c /\ g y <= &1
                ==> g(ring_sub c (t y) y) < &1) /\
           t z0 = z0 /\ (!y. y IN s0 ==> t y = y)
           ==> t x = x)`
  (LABEL_TAC "ne" o EQT_INTRO) THENL
   [X_GEN_TAC `x:C` THEN AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b /\ c ==> (d <=> e))
      ==> ((a /\ b /\ c /\ d ==> r) <=> (a /\ b /\ c /\ e ==> r))`) THEN
    USE_THEN "fixeq" (ACCEPT_TAC o SPEC `t:C->C` o EQT_ELIM);
    ALL_TAC] THEN
  EXISTS_TAC `tw:C->C->bool` THEN
  REMOVE_THEN "twz" MP_TAC THEN REMOVE_THEN "twu" (MP_TAC o EQT_ELIM) THEN
  REMOVE_THEN "twh" MP_TAC THEN
  SUBGOAL_THEN
   `{x:C | x IN E' /\ g x <= &1} = Os /\
    {x:C | x IN E' /\ (g:C->real) x <= rho} = {x | x IN Os /\ g x <= rho}`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    USE_THEN "e'" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    USE_THEN "os" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    USE_THEN "ne" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    CONJ_TAC THEN X_GEN_TAC `x:C` THENL
     [CONV_TAC TAUT;
      MATCH_MP_TAC(TAUT
       `(r ==> b) ==> ((a /\ f) /\ r <=> (a /\ b /\ f) /\ r)`) THEN
      DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `rho:real` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of the unit ball fixed by a family of Galois automorphisms,  *)
(* modulo the ball of a radius rho <= 1 inside them: the ideal and the       *)
(* equality of cosets.                                                       *)
(* ------------------------------------------------------------------------- *)

let GALOIS_FIXED_UNIT_BALL_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) h g Q rho O.
        field l /\ nonarchimedean_absolute_value l g /\
        ring_homomorphism (k,l) h /\ &0 < rho /\ rho <= &1 /\
        O = {x | x IN ring_carrier l /\ g x <= &1 /\
                 !t. t IN group_carrier(galois_group(k,l) h) /\ Q t
                     ==> t x = x}
        ==> O subring_of l /\
            ring_ideal (subring_generated l O) {x | x IN O /\ g x <= rho} /\
            (!x y. x IN O /\ y IN O
                   ==> (ring_coset (subring_generated l O)
                          {x | x IN O /\ g x <= rho} x =
                        ring_coset (subring_generated l O)
                          {x | x IN O /\ g x <= rho} y <=>
                        g(ring_sub l x y) <= rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:(B->B)->bool`]
    GALOIS_FIXED_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `ke = {x:B | x IN ring_carrier l /\
               !t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\ Q t
                   ==> t x = x}` THEN
  MATCH_MP_TAC NONARCHIMEDEAN_BALL_QUOTIENT THEN
  EXISTS_TAC `ke:B->bool` THEN
  UNDISCH_TAC `rho <= &1` THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "ke" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THENL
   [CONV_TAC TAUT;
    MATCH_MP_TAC(TAUT
     `(r ==> b) ==> ((a /\ b /\ f) /\ r <=> (a /\ f) /\ r)`) THEN
    DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `rho:real` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The radius of the sharp p-th root: from a X <= gp ge and                  *)
(* ge^(p-1) < gp X^(p-1) follows a^(p-1) < gp^p.                             *)
(* ------------------------------------------------------------------------- *)

let REAL_SHARP_ROOT_RADIUS = prove
 (`!a x gp ge p.
        2 <= p /\ &0 < x /\ &0 <= a /\ &0 < gp /\ &0 <= ge /\
        a * x <= gp * ge /\ ge pow (p - 1) < gp * x pow (p - 1)
        ==> a pow (p - 1) < gp pow p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x pow (p - 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `a pow (p - 1) * x pow (p - 1) < gp pow p * x pow (p - 1)`
  MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[REAL_LT_RMUL_EQ]] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  TRANS_TAC REAL_LET_TRANS `(gp * ge) pow (p - 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `gp pow p = gp pow (p - 1) * gp` SUBST1_TAC THENL
   [SUBGOAL_THEN `p = SUC(p - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [ASM_ARITH_TAC; REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
  ASM_SIMP_TAC[REAL_POW_LT]);;

(* ------------------------------------------------------------------------- *)
(* The twist and p-th powers, first step: if sum_j w_j z0^j is the p-th      *)
(* power of an element y of On, the twisted sum is a p-th power in On up to  *)
(* the ball of radius |p| |eta| (apply the twist homomorphism to y).         *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_TWIST_NEAR_PTH_POWER = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i k z0 et Ou On w y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        et IN ring_carrier c /\ ~(et = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t et = et) /\
        g et pow (p - 1) < g(ring_of_num c p) /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        On = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0 /\
                      (!q. q IN hopf_points (padic_integer_ring p,s,c)
                                 (hs,h o padic_integer_inclusion p)
                           ==> hopf_point_action s t q = q)
                      ==> t x = x} /\
        (!j. j < k ==> w j IN Ou) /\ y IN On /\
        ring_pow c y p =
        ring_sum c {j | j < k} (\j. ring_mul c (w j) (ring_pow c z0 j))
        ==> ?y1. y1 IN On /\
                 (ring_sum c {j | j < k}
                   (\j. ring_mul c (w j)
                         (ring_pow c
                           (ring_mul c z0 (ring_add c (ring_1 c) et)) j)))
                 IN On /\
                 g(ring_sub c (ring_pow c y1 p)
                    (ring_sum c {j | j < k}
                   (\j. ring_mul c (w j)
                         (ring_pow c
                           (ring_mul c z0 (ring_add c (ring_1 c) et)) j))))
                 <= g(ring_of_num c p) * g et`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "feta" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ouq" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "onq" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "ypow" o EQT_INTRO)))))))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `k:num`; `z0:C`; `et:C`; `Ou:C->bool`;
                 `On:C->bool`] FLAT_POINTS_TWIST_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:C->C->bool` (CONJUNCTS_THEN2
   (LABEL_TAC "twh") (CONJUNCTS_THEN2 (LABEL_TAC "twu" o EQT_INTRO)
     (LABEL_TAC "twz")))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP REAL_LT_IMP_LE (el 2 (CONJUNCTS th)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `&0 < (g:C->real) et /\ g et <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`p - 1`; `(g:C->real) et`] REAL_POW_LE_1) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (g:C->real)(ring_of_num c p) * g(et:C) /\
    (g:C->real)(ring_of_num c p) * g(et:C) <= &1 /\
    ((g:C->real)(ring_of_num c p) * g(et:C)) pow (p - 1) <
    g(ring_of_num c p) pow p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_POW_MUL] THEN
      SUBGOAL_THEN `p = SUC(p - 1)`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_pow] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT]];
    ALL_TAC] THEN
  ABBREV_TAC `rho = (g:C->real)(ring_of_num c p) * g(et:C)` THEN
  MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`;
                 `\t:C->C.
                    (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    t z0 = z0 /\
                    (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                               (hs:(num->int->bool)->B,
                                h o padic_integer_inclusion p)
                         ==> hopf_point_action s t q = q)`;
                 `rho:real`; `On:C->bool`]
    GALOIS_FIXED_UNIT_BALL_QUOTIENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ceq" o EQT_INTRO))) THEN
  ABBREV_TAC
   `Q = quotient_ring (subring_generated c (On:C->bool))
                      {x | x IN On /\ (g:C->real) x <= rho}` THEN
  ABBREV_TAC
   `cs = ring_coset (subring_generated c (On:C->bool))
                    {x | x IN On /\ (g:C->real) x <= rho}` THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (On:C->bool)) = On`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (On:C->bool),Q)
                      (cs:C->C->bool) /\
    ring_carrier(Q:(C->bool)ring) = IMAGE cs On`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Q"; "cs"] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (On:C->bool)`;
                     `{x:C | x IN On /\ (g:C->real) x <= rho}`]
        (CONJUNCT1 QUOTIENT_RING)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN On <=>
          x IN ring_carrier c /\ g x <= &1 /\
          (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\
               (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                          (hs:(num->int->bool)->B,
                           h o padic_integer_inclusion p)
                    ==> hopf_point_action s t q = q)
               ==> t x = x)`
  (LABEL_TAC "onm" o EQT_INTRO) THENL
   [USE_THEN "onq" (fun th -> REWRITE_TAC[EQT_ELIM th; IN_ELIM_THM]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Ou ==> x IN On` ASSUME_TAC THENL
   [USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    USE_THEN "onm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "fx"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "fx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z0:C) IN On /\ (et:C) IN On` STRIP_ASSUME_TAC THENL
   [USE_THEN "onm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "feta" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 c IN On /\ ring_add c (ring_1 c) (et:C) IN On /\
    ring_mul c z0 (ring_add c (ring_1 c) et) IN On`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (b ==> c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < k ==> (w:num->C) j IN On` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (On:C->bool)`; `Q:(C->bool)ring`;
                 `tw:C->C->bool`; `y:C`] RING_HOMOMORPHISM_IN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:C` (CONJUNCTS_THEN2
    (LABEL_TAC "ty" o EQT_INTRO) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_pow c (y1:C) p IN On /\
    (ring_sum c {j | j < k}
                   (\j. ring_mul c (w j)
                         (ring_pow c
                           (ring_mul c z0 (ring_add c (ring_1 c) et)) j)))
    IN On`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW]];
    ALL_TAC] THEN
  EXISTS_TAC `y1:C` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ceq" (MP_TAC o SPECL
   [`ring_pow c (y1:C) p`;
    `ring_sum (c:C ring) {j | j < k}
                   (\j. ring_mul c (w j)
                         (ring_pow c
                           (ring_mul c z0 (ring_add c (ring_1 c) et)) j))`] o
    EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS `ring_pow Q ((tw:C->C->bool) y) p` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (On:C->bool)`; `Q:(C->bool)ring`;
                   `cs:C->C->bool`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPECL [`y1:C`; `p:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "ty" (ACCEPT_TAC o EQT_ELIM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (On:C->bool)`; `Q:(C->bool)ring`;
                 `tw:C->C->bool`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`y:C`; `p:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "ypow" (SUBST1_TAC o EQT_ELIM) THEN
  MP_TAC(ISPECL [`c:C ring`; `Q:(C->bool)ring`; `On:C->bool`;
                 `tw:C->C->bool`; `k:num`; `w:num->C`; `z0:C`]
    SUBRING_HOMOMORPHISM_SUM_MUL_POW) THEN
  MP_TAC(ISPECL [`c:C ring`; `Q:(C->bool)ring`; `On:C->bool`;
                 `cs:C->C->bool`; `k:num`; `w:num->C`;
                 `ring_mul c z0 (ring_add c (ring_1 c) et):C`]
    SUBRING_HOMOMORPHISM_SUM_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2])) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "twu" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The radius of the twist is below X when ge^(p-1) < gp X^(p-1).            *)
(* ------------------------------------------------------------------------- *)

let REAL_TWIST_RADIUS_LT = prove
 (`!x gp ge p.
        2 <= p /\ &0 < x /\ &0 < gp /\ gp < &1 /\ &0 <= ge /\
        ge pow (p - 1) < gp * x pow (p - 1)
        ==> gp * ge < x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LT2_REV THEN
  EXISTS_TAC `p - 1` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  TRANS_TAC REAL_LTE_TRANS `gp pow (p - 1) * (gp * x pow (p - 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Twists keep the p-th powers of N: if x = sum_j w_j z0^j is the p-th power *)
(* of an element y fixed by the inertia elements that fix z0 and the points, *)
(* and |eta|^(p-1) < |p| |x|^(p-1), then the twisted sum is such a p-th      *)
(* power too: it is a p-th power up to a factor near 1 by the twist          *)
(* homomorphism, and the factor has a p-th root in the field it generates.   *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_TWIST_PTH_POWER = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i k z0 et Ou w y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        et IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t et = et) /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        (!j. j < k ==> w j IN Ou) /\
        y IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y) /\
        ring_pow c y p =
        ring_sum c {j | j < k} (\j. ring_mul c (w j) (ring_pow c z0 j)) /\
        g et pow (p - 1) <
        g(ring_of_num c p) * g(ring_pow c y p) pow (p - 1)
        ==> ?y'. y' IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0 /\
                      (!q. q IN hopf_points (padic_integer_ring p,s,c)
                                 (hs,h o padic_integer_inclusion p)
                           ==> hopf_point_action s t q = q)
                      ==> t y' = y') /\
                 ring_pow c y' p =
                 ring_sum c {j | j < k}
                    (\j. ring_mul c (w j)
                          (ring_pow c
                            (ring_mul c z0 (ring_add c (ring_1 c) et)) j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "feta" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "ouq" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "yfix" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "ypow" o EQT_INTRO)
   ASSUME_TAC)))))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `et:C = ring_0 c` THENL
   [EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP REAL_LT_IMP_LE (el 2 (CONJUNCTS th)))) THEN
  SUBGOAL_THEN `(Ou:C->bool) subring_of c` ASSUME_TAC THENL
   [USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    MATCH_MP_TAC GALOIS_FIXED_UNIT_BALL_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Ou ==> x IN ring_carrier c /\ g x <= &1`
  ASSUME_TAC THENL
   [USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (y:C) p IN ring_carrier c /\ g(ring_pow c y p) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    USE_THEN "ypow" (SUBST1_TAC o EQT_ELIM) THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_POS] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= (g:C->real)(w(j:num)) /\ &0 <= g(z0:C)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
      EXISTS_TAC `c:C ring` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real) et` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real)(ring_pow c y p)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_binary "real_lt" (concl th) &&
      can (find_term (fun t -> t = `(p:num) - 1`)) (concl th))) THEN
    SUBGOAL_THEN `(g:C->real)(ring_pow c y p) = &0` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c (y:C) p`]
        ABSOLUTE_VALUE_POS) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ZERO] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p - 1 = 0)`; REAL_MUL_RZERO] THEN
    REWRITE_TAC[REAL_NOT_LT] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) et pow (p - 1) < g(ring_of_num c p)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_binary "real_lt" (concl th) &&
         can (find_term (fun t -> t = `(p:num) - 1`)) (concl th)
      then MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LTE_TRANS) th)
      else NO_TAC) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_1_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) et < &1 /\ g et <= &1` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x < &1 ==> x < &1 /\ x <= &1`) THEN
    REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p - 1`; `(g:C->real) et`] REAL_POW_LE_1) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) y <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `(g:C->real) y`] REAL_POW_LT_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(g:C->real)(ring_pow c y p) <= &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `On = {x:C | x IN ring_carrier c /\ g x <= &1 /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0 /\
                  (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                                 (hs:(num->int->bool)->B,
                                  h o padic_integer_inclusion p)
                           ==> hopf_point_action s t q = q)
                  ==> t x = x}` THEN
  SUBGOAL_THEN `(y:C) IN On` ASSUME_TAC THENL
   [EXPAND_TAC "On" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `k:num`; `z0:C`; `et:C`; `Ou:C->bool`;
                 `On:C->bool`; `w:num->C`; `y:C`]
    FLAT_POINTS_TWIST_NEAR_PTH_POWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "On" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:C` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "y1fix" o EQT_INTRO)))
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "xefix" o EQT_INTRO)))
     (LABEL_TAC "near")))) THEN
  ABBREV_TAC
   `xe:C = ring_sum c {j | j < k}
             (\j. ring_mul c (w j)
                   (ring_pow c
                     (ring_mul c z0 (ring_add c (ring_1 c) et)) j))` THEN
  ABBREV_TAC `yp:C = ring_pow c y p` THEN
  ABBREV_TAC `yy:C = ring_pow c y1 p` THEN
  SUBGOAL_THEN `(yy:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "yy" THEN MATCH_MP_TAC RING_POW THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_sub c xe yp) <= g et * g yp`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `k:num`; `z0:C`; `et:C`; `Ou:C->bool`;
                   `w:num->C`] PADIC_TAME_TWIST_NEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ypow" (fun th -> REWRITE_TAC[GSYM(EQT_ELIM th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) xe = g yp` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `yp:C`; `ring_sub c xe yp:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN `ring_add c yp (ring_sub c xe yp):C = xe` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(xe:C) IN ring_carrier c`; `(yp:C) IN ring_carrier c`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      DISCH_THEN MATCH_MP_TAC] THEN
    TRANS_TAC REAL_LET_TRANS `(g:C->real) et * g(yp:C)` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_of_num c p) * g(et:C) < g(yp:C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_TWIST_RADIUS_LT THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) yy = g(yp:C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `xe:C`; `ring_sub c yy xe:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN `ring_add c xe (ring_sub c yy xe):C = yy` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(xe:C) IN ring_carrier c`; `(yy:C) IN ring_carrier c`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      DISCH_THEN MATCH_MP_TAC] THEN
    USE_THEN "near" MP_TAC THEN
    UNDISCH_TAC `(g:C->real)(ring_of_num c p) * g(et:C) < g(yp:C)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(yy:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(g:C->real)(ring_0 c) = g(yp:C)` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
    UNDISCH_TAC `&0 < (g:C->real) yp` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?v:C. v IN ring_carrier c /\ ring_mul c v yy = xe`
  (X_CHOOSE_THEN `v:C` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_mul c xe (ring_inv c yy):C` THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c v (ring_1 c)) pow (p - 1) <
    g(ring_of_num c p) pow p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SHARP_ROOT_RADIUS THEN
    MAP_EVERY EXISTS_TAC [`(g:C->real) yp`; `(g:C->real) et`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
      ASM_SIMP_TAC[RING_SUB; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:C->real)(ring_sub c v (ring_1 c)) * g(yp:C) =
      g(ring_sub c yy xe)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `(g:C->real) yp` &&
        lhand(concl th) = `(g:C->real) yy`)) THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                     `ring_sub c v (ring_1 c):C`; `yy:C`]
        ABSOLUTE_VALUE_MUL) THEN
      ASM_SIMP_TAC[RING_SUB; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_mul c (ring_sub c v (ring_1 c)) yy:C =
        ring_sub c (ring_mul c v yy) yy`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(v:C) IN ring_carrier c`; `(yy:C) IN ring_carrier c`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_SUB THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "near" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `v:C`] PADIC_PTH_ROOT_NEAR_ONE_SHARP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:C` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN `(y2:C) IN ring_carrier c` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      (ISPEC `c:C ring` RING_CARRIER_SUBFIELD_GENERATED_SUBSET)));
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul c y1 y2:C` THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_POW] THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`c:C ring`; `yy:C`; `v:C`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(t:C->C) y1 = y1 /\ t xe = xe` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "y1fix" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      USE_THEN "xefix" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) yy = yy` ASSUME_TAC THENL
   [MP_TAC(SPECL [`y1:C`; `p:num`] (MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) v IN ring_carrier c` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `c:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) v = v` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `yy:C`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(SPECL [`v:C`; `yy:C`] (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) y2 = y2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `t:C->C`; `{v:C}`; `y2:C`]
      GALOIS_GROUP_FIXES_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    TRY(DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`y1:C`; `y2:C`] (MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Galois automorphism fixes the points exactly if it fixes the finitely   *)
(* many values that generate their field.                                    *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_FIXERS_FINITE = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs
        ==> ?s0. FINITE s0 /\ s0 SUBSET ring_carrier c /\
                 !t. t IN group_carrier
                           (galois_group(padic_number_field p,c) h)
                     ==> ((!q. q IN hopf_points (padic_integer_ring p,s,c)
                                      (hs,h o padic_integer_inclusion p)
                               ==> hopf_point_action s t q = q) <=>
                          (!y. y IN s0 ==> t y = y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] FLAT_POINTS_FIELD_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Gam = hopf_points (padic_integer_ring p,s:B ring,c:C ring)
            (hs:(num->int->bool)->B,
             (h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p)` THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[SUBSET] th))
     (CONJUNCTS_THEN2 (LABEL_TAC "s0v" o EQT_INTRO)
       (LABEL_TAC "pv" o EQT_INTRO))))) THEN
  SUBGOAL_THEN
   `!t q. q IN Gam
          ==> (hopf_point_action (s:B ring) (t:C->C) q = q <=>
               !x. x IN ring_carrier s ==> t(q x) = q x)`
  (LABEL_TAC "pfix" o EQT_INTRO) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
      `hs:(num->int->bool)->B`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`; `t:C->C`; `q:B->C`]
      HOPF_POINT_ACTION_EQ_SELF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN s0 ==> t y = y)
        ==> !q x. q IN Gam /\ x IN ring_carrier s ==> t((q:B->C) x) = q x`
  (LABEL_TAC "H3" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`q:B->C`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `t:C->C`; `s0:C->bool`; `(q:B->C) x`]
      GALOIS_GROUP_FIXES_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pv" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `s0:C->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "s0v" (MP_TAC o SPEC `y:C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:B->C` (X_CHOOSE_THEN `x:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          SUBST1_TAC)))) THEN
      USE_THEN "pfix" (MP_TAC o SPECL [`t:C->C`; `q:B->C`] o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:B->C` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `hopf_point_action:B ring->(C->C)->(B->C)->B->C`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
      USE_THEN "pfix" (MP_TAC o SPECL [`t:C->C`; `q:B->C`] o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "H3" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element fixed by the inertia with absolute value below 1 has absolute  *)
(* value at most |p|.                                                        *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_FIXED_NONUNIT_VALUE = prove
 (`!p (c:C ring) h g w.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        w IN ring_carrier c /\ g w < &1 /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t w = w)
        ==> g w <= g(ring_of_num c p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "wf" o EQT_INTRO)))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `w:C = ring_0 c` THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `1`; `ring_of_num c p:C`]
    PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_POW_1; DIVIDES_ONE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:C` o last o CONJUNCTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "wf" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(g:C->real)(ring_of_num c p)`; `n:int`; `&0:int`]
    REAL_ZPOW_MONO_INV_LT_EQ) THEN
  MP_TAC(ISPECL [`(g:C->real)(ring_of_num c p)`; `n:int`; `&1:int`]
    REAL_ZPOW_MONO_INV_LE_EQ) THEN
  UNDISCH_TAC `(g:C->real) w < &1` THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0; REAL_ZPOW_1] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The roots of unity of order prime to p: infinitely many, in Ou, of        *)
(* absolute value 1, and two different ones differ by a unit.                *)
(* ------------------------------------------------------------------------- *)

let PADIC_ROOTS_OF_UNITY_UNITS = prove
 (`!p (c:C ring) h g Ou tt.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        tt = {z | z IN ring_carrier c /\
                  ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c}
        ==> INFINITE tt /\
            (!a. a IN tt ==> a IN Ou /\ a IN ring_carrier c /\ g a = &1) /\
            (!a b. a IN tt /\ b IN tt /\ ~(a = b)
                   ==> g(ring_sub c a b) = &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:C->bool`))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!a:C. a IN ring_carrier c /\
          (?n. ~(p divides n) /\ ring_pow c a n = ring_1 c)
          ==> g a <= &1 /\ g a = &1 /\
              (!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1)
                   ==> t a = a)`
  (LABEL_TAC "rep" o EQT_INTRO) THENL
   [X_GEN_TAC `a:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `a:C`]
      PADIC_REPRESENTATIVES_INERTIA_FIXED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(a:C = ring_0 c)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow c (ring_0 c:C) n = ring_1 c` THEN
      ASM_SIMP_TAC[RING_POW_ZERO] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p divides n)` THEN ASM_REWRITE_TAC[DIVIDES_0];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_ROOTS_OF_UNITY_INFINITE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:C` THEN STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ ~(x < &1) ==> x = &1`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `a:C`; `b:C`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(g:C->real) a = &1 /\ g b = &1`
       (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
      CONJ_TAC THENL
       [USE_THEN "rep" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]];
        USE_THEN "rep" (MP_TAC o SPEC `b:C` o EQT_ELIM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN EXISTS_TAC `n':num` THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]]];
      DISCH_TAC THEN UNDISCH_TAC `~(a:C = b)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC PADIC_ROOTS_OF_UNITY_RESIDUE_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC
       [`p:num`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `g:C->real`; `n:num`; `n':num`] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of the tame level e = (p - 1) e1 and of the exponents of the   *)
(* Kummer level.                                                             *)
(* ------------------------------------------------------------------------- *)

let TAME_LEVEL_ARITH = prove
 (`!p e1. prime p /\ ~(p divides e1)
          ==> 2 <= p /\ ~(e1 = 0) /\ ~(p divides (p - 1) * e1) /\
              ~(p * e1 = 0) /\ p * e1 = (p - 1) * e1 + e1 /\
              ~(p divides (p * e1 - 1)) /\
              (p - 1) * (p * e1 - 1) <= p * ((p - 1) * e1) /\
              (p * e1 - 1) + 1 = p * e1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(e1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(p divides 0)` THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p * e1 = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(p * e1 - 1) + 1 = p * e1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p - 1`; `e1:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ARITH_RULE `e1 = 1 * e1`] THEN
    REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p * e1 - 1`; `1`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[DIVIDES_ONE] THEN
    SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `p * ((p - 1) * e1) = (p - 1) * (p * e1)` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC]);;

let KUMMER_KEY_ARITH = prove
 (`!p e1 i0 r l.
        2 <= p /\ i0 + 1 < (p - 1) * e1 /\ l + i0 + 1 = p * e1 + r /\
        p * e1 = (p - 1) * e1 + e1 /\ ~(p * e1 = 0)
        ==> ~(l = 0) /\ (p - 1) * e1 + r * (p - 1) < l * (p - 1) /\
            i0 + l = (p * e1 - 1) + r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `e1 + r + 1 <= l` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    SUBGOAL_THEN `(e1 + r + 1) * (p - 1) <= l * (p - 1)` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
    MP_TAC(SPECL [`e1:num`; `p - 1`] MULT_SYM) THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two elements xa, xb of the tame field of the same absolute value          *)
(* |z0|^r with |xa - xb| = |z0|^(p e1 - 1 + r): the quotient xa / xb is a    *)
(* unit of exact level p e1 - 1, so it is no p-th power in the tame field.   *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_PTH_POWER_RATIO = prove
 (`!p (c:C ring) h g e1 z0 r xa xb q.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e1) /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        xa IN ring_carrier c /\ xb IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t xa = xa) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t xb = xb) /\
        g xa = g z0 pow r /\ g xb = g z0 pow r /\
        g(ring_sub c xa xb) = g z0 pow ((p * e1 - 1) + r) /\
        q IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t q = q) /\
        ring_mul c (ring_pow c q p) xb = xa
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fa" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "fb" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "ga" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "gb" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "gd" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fq" o EQT_INTRO)
   (LABEL_TAC "qeq" o EQT_INTRO)))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] TAME_LEVEL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  ABBREV_TAC `k = (p - 1) * e1` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`;
                 `{x:C | x IN ring_carrier c /\
               !t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t x = x}`;
                 `{x:C | x IN ring_carrier c /\ g x <= &1 /\
               !t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t x = x}`]
    PADIC_TAME_FIELD_LEVELS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Mf = {x:C | x IN ring_carrier c /\
                   !t. t IN group_carrier
                             (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t x = x}` THEN
  ABBREV_TAC
   `Om = {x:C | x IN ring_carrier c /\ g x <= &1 /\
                   !t. t IN group_carrier
                             (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t x = x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "omm" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `m:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "pu" o EQT_INTRO)
           (K ALL_TAC)))))))))))))))))) THEN
  SUBGOAL_THEN
   `!x:C. x IN Mf <=>
          x IN ring_carrier c /\
          (!t. t IN group_carrier
                     (galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0
               ==> t x = x)`
  (LABEL_TAC "mfm" o EQT_INTRO) THENL
   [EXPAND_TAC "Mf" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real) xb /\ ~(xb:C = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [USE_THEN "gb" (SUBST1_TAC o EQT_ELIM) THEN ASM_SIMP_TAC[REAL_POW_LT];
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `&0 < (g:C->real)(ring_0 c)` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?u:C. u IN ring_carrier c /\ ring_mul c u xb = xa`
  (X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_mul c xa (ring_inv c xb):C` THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> t (u:C) = u`
  (LABEL_TAC "fu" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `(t:C->C) xa = xa /\ t xb = xb` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "fa" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
        USE_THEN "fb" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:C->C) u IN ring_carrier c` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `xb:C`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(SPECL [`u:C`; `xb:C`] (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (q:C) p = u` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `xb:C`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) u = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `(g:C->real) z0 pow r` THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ; REAL_MUL_LID] THEN
    MP_TAC(AP_TERM `g:C->real` (ASSUME `ring_mul c u xb:C = xa`)) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    USE_THEN "ga" (SUBST1_TAC o EQT_ELIM) THEN
    USE_THEN "gb" (SUBST1_TAC o EQT_ELIM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c u (ring_1 c)) = g z0 pow (p * e1 - 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `(g:C->real) z0 pow r` THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ] THEN
    REWRITE_TAC[GSYM REAL_POW_ADD] THEN
    USE_THEN "gd" (SUBST1_TAC o SYM o EQT_ELIM) THEN
    USE_THEN "gb" (SUBST1_TAC o SYM o EQT_ELIM) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                   `ring_sub c u (ring_1 c):C`; `xb:C`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_mul c (ring_sub c u (ring_1 c)) xb:C =
      ring_sub c (ring_mul c u xb) xb`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(u:C) IN ring_carrier c`; `(xb:C) IN ring_carrier c`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) q <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `(g:C->real) q`] REAL_POW_LT_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(AP_TERM `g:C->real` (ASSUME `ring_pow c (q:C) p = u`)) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:C) IN Mf /\ (q:C) IN Mf /\ q IN Om` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "mfm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "mfm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "omm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:C) IN principal_units (subring_generated c Om) m (p * e1 - 1) /\
    ~(u IN principal_units (subring_generated c Om) m (p * e1))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "pu" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    ASM_SIMP_TAC[REAL_POW_MONO_INV_LE_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (Om:C->bool)) = Om`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`; `m:C->bool`; `p:num`;
                 `k:num`; `p * e1 - 1`; `u:C`]
    PRINCIPAL_UNITS_NOT_PRIME_POW) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `q:C`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The family of the Kummer level: y fixed by the inertia elements that fix  *)
(* z0 and the points, y^p = X = sum_j w_j z0^j of absolute value |z0|^r, and *)
(* an exponent l with l + i0 + 1 = p e1 + r, i0 + 1 < e. For every unit a of *)
(* Ou the sum X_a twisted by eta = a z0^l is again such a p-th power, lies   *)
(* in the tame field and has the absolute value of X.                        *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_KUMMER_TWIST_FAMILY = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i e1 z0 Ou w i0 r l y a.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides e1) /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        (!j. j < (p - 1) * e1 ==> w j IN Ou) /\
        i0 + 1 < (p - 1) * e1 /\ l + i0 + 1 = p * e1 + r /\
        y IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y) /\
        ring_pow c y p =
        ring_sum c {j | j < (p - 1) * e1}
          (\j. ring_mul c (w j) (ring_pow c z0 j)) /\
        g(ring_pow c y p) = g z0 pow r /\
        a IN Ou /\ g a = &1
        ==> ?y' xa.
               xa =
               ring_sum c {j | j < (p - 1) * e1}
                (\j. ring_mul c (w j)
                      (ring_pow c
                        (ring_mul c z0
                          (ring_add c (ring_1 c)
                            (ring_mul c a (ring_pow c z0 l)))) j)) /\
               y' IN ring_carrier c /\
               (!t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    t z0 = z0 /\
                    (!q. q IN hopf_points (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p)
                         ==> hopf_point_action s t q = q)
                    ==> t y' = y') /\
               ring_pow c y' p = xa /\ xa IN ring_carrier c /\
               (!t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    t z0 = z0
                    ==> t xa = xa) /\
               g xa = g z0 pow r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ouq" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "yfix" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "ypow" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "gy" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   ASSUME_TAC)))))))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] TAME_LEVEL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pe" o EQT_INTRO) (K ALL_TAC)))))) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`; `i0:num`; `r:num`; `l:num`]
    KUMMER_KEY_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  ABBREV_TAC `k = (p - 1) * e1` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "gpk" o EQT_INTRO) (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `(a:C) IN ring_carrier c /\
    (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
         (!y. y IN ring_carrier c /\ g y <= &1
              ==> g(ring_sub c (t y) y) < &1)
         ==> t a = a)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "afix" o EQT_INTRO)) THENL
   [UNDISCH_TAC `(a:C) IN Ou` THEN
    USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c a (ring_pow c z0 l):C IN ring_carrier c /\
    (g:C->real)(ring_mul c a (ring_pow c z0 l)) = g z0 pow l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW;
                 REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> ring_homomorphism (c,c) t /\ t (a:C) = a /\
            t (ring_mul c a (ring_pow c z0 l)) =
            ring_mul c a (ring_pow c z0 l)`
  (LABEL_TAC "hfix" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `(t:C->C) a = a` ASSUME_TAC THENL
     [USE_THEN "afix" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:C`; `ring_pow c z0 l:C`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    MP_TAC(SPECL [`z0:C`; `l:num`]
     (MATCH_MP RING_HOMOMORPHISM_POW
       (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_SIMP_TAC[RING_POW] THEN TRY(DISCH_TAC THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_mul c a (ring_pow c z0 l)) pow (p - 1) <
    g(ring_of_num c p) * g(ring_pow c y p) pow (p - 1)`
  ASSUME_TAC THENL
   [USE_THEN "gy" (SUBST1_TAC o EQT_ELIM) THEN
    USE_THEN "gpk" (SUBST1_TAC o SYM o EQT_ELIM) THEN
    ASM_REWRITE_TAC[REAL_POW_POW; GSYM REAL_POW_ADD] THEN
    ASM_SIMP_TAC[REAL_POW_MONO_INV_LT_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `k:num`; `z0:C`;
                 `ring_mul c a (ring_pow c z0 l):C`; `Ou:C->bool`;
                 `w:num->C`; `y:C`] FLAT_POINTS_TWIST_PTH_POWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "hfix" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "y1fix" o EQT_INTRO) ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`y':C`;
    `ring_sum (c:C ring) {j | j < k}
       (\j. ring_mul c (w j)
             (ring_pow c
               (ring_mul c z0
                 (ring_add c (ring_1 c)
                   (ring_mul c a (ring_pow c z0 l)))) j))`] THEN
  ASM_REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "hfix" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    SUBGOAL_THEN
     `(t:C->C)
       (ring_mul c z0
         (ring_add c (ring_1 c) (ring_mul c a (ring_pow c z0 l)))) =
      ring_mul c z0
        (ring_add c (ring_1 c) (ring_mul c a (ring_pow c z0 l)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_ADD) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`; `k:num`; `w:num->C`;
                   `ring_mul c z0
                     (ring_add c (ring_1 c)
                       (ring_mul c a (ring_pow c z0 l))):C`]
      RING_HOMOMORPHISM_SUM_MUL_POW) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1] THEN
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `!j. j < k ==> (w:num->C) j IN Ou` THEN
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `!j. j < k ==> (w:num->C) j IN Ou` THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `xa:C =
    ring_sum c {j | j < k}
     (\j. ring_mul c (w j)
           (ring_pow c
             (ring_mul c z0
               (ring_add c (ring_1 c)
                 (ring_mul c a (ring_pow c z0 l)))) j))` THEN
  ABBREV_TAC `yp:C = ring_pow c y p` THEN
  SUBGOAL_THEN `(xa:C) IN ring_carrier c /\ (yp:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xa"; "yp"] THEN REWRITE_TAC[RING_SUM] THEN
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`;
                 `ring_mul c a (ring_pow c z0 l):C`; `Ou:C->bool`;
                 `w:num->C`] PADIC_TAME_TWIST_NEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_POW_1_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  USE_THEN "ypow" (fun th -> REWRITE_TAC[GSYM(EQT_ELIM th)]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "gy" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `yp:C`; `ring_sub c xa yp:C`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN `ring_add c yp (ring_sub c xa yp):C = xa` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(xa:C) IN ring_carrier c`; `(yp:C) IN ring_carrier c`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  USE_THEN "gy" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `(g:C->real) z0 pow l * g z0 pow r` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_POW_1_LT; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The key to the Kummer level. A sum X = sum_j w_j z0^j (j < e =            *)
(* (p - 1) e1) with a unit coefficient at an index i0 prime to p,            *)
(* i0 + 1 < e, and coefficients of absolute value below 1 at the indices     *)
(* between 0 and i0 is not the p-th power of an element fixed by the inertia *)
(* elements that fix z0 and the points: the twists of X by the infinitely    *)
(* many roots of unity of order prime to p would all be such p-th powers,    *)
(* two of them with roots in the same class modulo the tame field, and their *)
(* quotient is a unit of exact level p e1 - 1 of the tame field.             *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_KUMMER_KEY = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i e1 z0 Ou w i0 r l y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides e1) /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        (!j. j < (p - 1) * e1 ==> w j IN Ou) /\
        i0 + 1 < (p - 1) * e1 /\ ~(p divides i0) /\
        g(w i0) = &1 /\ (!j. 0 < j /\ j < i0 ==> g(w j) < &1) /\
        l + i0 + 1 = p * e1 + r /\
        y IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y) /\
        ring_pow c y p =
        ring_sum c {j | j < (p - 1) * e1}
          (\j. ring_mul c (w j) (ring_pow c z0 j)) /\
        g(ring_pow c y p) = g z0 pow r
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ouq" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wlow" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "yfix" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "ypow" o EQT_INTRO)
   (LABEL_TAC "gy" o EQT_INTRO)))))))))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] TAME_LEVEL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pe" o EQT_INTRO) (K ALL_TAC)))))) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`; `i0:num`; `r:num`; `l:num`]
    KUMMER_KEY_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `Ou:C->bool`;
                 `{z:C | z IN ring_carrier c /\
             ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c}`]
    PADIC_ROOTS_OF_UNITY_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `tt = {z:C | z IN ring_carrier c /\
             ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "tu" o EQT_INTRO) (LABEL_TAC "td" o EQT_INTRO))) THEN
  SUBGOAL_THEN
   `?yt xt. !a. a IN tt
              ==> xt a =
                  ring_sum (c:C ring) {j | j < (p - 1) * e1}
                   (\j. ring_mul c (w j)
                         (ring_pow c
                           (ring_mul c z0
                             (ring_add c (ring_1 c)
                               (ring_mul c a (ring_pow c z0 l)))) j)) /\
                  yt a IN ring_carrier c /\
                  (!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0 /\
                  (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                             (hs:(num->int->bool)->B,
                              h o padic_integer_inclusion p)
                       ==> hopf_point_action s t q = q)
                  ==> t ((yt:C->C) a) = yt a) /\
                  ring_pow c (yt a) p = xt a /\ xt a IN ring_carrier c /\
                  (!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t ((xt:C->C) a) = xt a) /\
                  g(xt a) = g z0 pow r`
  (X_CHOOSE_THEN `yt:C->C` (X_CHOOSE_THEN `xt:C->C`
    (LABEL_TAC "fam" o EQT_INTRO))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    USE_THEN "tu" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `e1:num`; `z0:C`;
                   `Ou:C->bool`; `w:num->C`; `i0:num`; `r:num`; `l:num`;
                   `y:C`; `a:C`] FLAT_POINTS_KUMMER_TWIST_FAMILY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':C` (X_CHOOSE_THEN `xa:C`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`y':C`; `xa:C`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] FLAT_POINTS_FIXERS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fp" o EQT_INTRO)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`; `s0:C->bool`]
    PADIC_TAME_LEVEL_FINITE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(C->C)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rh" o EQT_INTRO)
     (LABEL_TAC "rt" o EQT_INTRO)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gal" o EQT_INTRO o CONJUNCT1) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`] ROOTS_OF_UNITY_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `mup = {x:C | x IN ring_carrier c /\ ring_pow c x p = ring_1 c}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!a. a IN tt
        ==> (yt:C->C) a IN ring_carrier c /\ ~(yt a = ring_0 c) /\
            (xt:C->C) a IN ring_carrier c /\ ~(xt a = ring_0 c) /\
            ring_pow c (yt a) p = xt a`
  (LABEL_TAC "nz" o EQT_INTRO) THENL
   [X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
        ASSUME_TAC)))))) THEN
    SUBGOAL_THEN `~((xt:C->C) a = ring_0 c)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `(g:C->real)((xt:C->C) a) = g z0 pow r` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&0 = x)`) THEN
      MATCH_MP_TAC REAL_POW_LT THEN
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `g:C->real`; `(p - 1) * e1`; `z0:C`]
        PADIC_TAME_VALUE_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow c (ring_0 c:C) p = (xt:C->C) a` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_RULE `2 <= p ==> ~(p = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a r. a IN tt /\ r IN R
          ==> ring_mul c (ring_mul c (r ((yt:C->C) a)) (ring_inv c (yt a)))
                         (yt a) = r (yt a) /\
              ring_mul c (r (yt a)) (ring_inv c (yt a)) IN mup /\
              ~(r (yt a) = ring_0 c) /\ r (yt a) IN ring_carrier c`
  (LABEL_TAC "pa" o EQT_INTRO) THENL
   [MAP_EVERY X_GEN_TAC [`a:C`; `r:C->C`] THEN STRIP_TAC THEN
    USE_THEN "nz" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "rh" (MP_TAC o SPEC `r:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "gal" (MP_TAC o SPEC `r:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "rinj" o EQT_INTRO))) THEN
    SUBGOAL_THEN `(r:C->C)((yt:C->C) a) IN ring_carrier c` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((r:C->C)((yt:C->C) a) = ring_0 c)` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (c,c) (r:C->C)`)) THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [SYM th]) THEN
      USE_THEN "rinj" (fun th ->
        DISCH_THEN(MP_TAC o MATCH_MP (EQT_ELIM th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul c (ring_mul c (r ((yt:C->C) a)) (ring_inv c (yt a)))
                 (yt a):C = r (yt a)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "mup" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN
      CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC RING_INV] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `(xt:C->C) a`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID] THEN
    SUBGOAL_THEN `(xt:C->C) a = ring_pow c ((yt:C->C) a) p`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`;
                   `ring_mul c ((r:C->C)((yt:C->C) a)) (ring_inv c (yt a))`;
                   `(yt:C->C) a`; `p:num`] RING_MUL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`(yt:C->C) a`; `p:num`] (MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism (c,c) (r:C->C)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fam" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fc:C->(C->C)->C.
      !a r. fc a r =
            if r IN R
            then ring_mul c (r ((yt:C->C) a)) (ring_inv c (yt a))
            else ring_0 c`
  (X_CHOOSE_THEN `fc:C->(C->C)->C` (LABEL_TAC "ffdef" o EQT_INTRO)) THENL
   [EXISTS_TAC
     `\(a:C) (r:C->C).
          if r IN R
          then ring_mul c (r ((yt:C->C) a)) (ring_inv c (yt a))
          else ring_0 c` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (fc:C->(C->C)->C) tt)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f:(C->C)->C | (!x. x IN R ==> f x IN mup) /\
                    (!x. ~(x IN R) ==> f x = ring_0 c)}` THEN
    CONJ_TAC THENL
     [MP_TAC(INST [`ring_0 (c:C ring)`,`d:C`]
       (ISPECL [`R:(C->C)->bool`; `mup:C->bool`] FINITE_FUNSPACE)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:C` THEN DISCH_TAC THEN
      USE_THEN "ffdef" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      CONJ_TAC THEN X_GEN_TAC `r:C->C` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "pa" (MP_TAC o SPECL [`a:C`; `r:C->C`] o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a b:C. a IN tt /\ b IN tt /\ ~(a = b) /\
            (fc:C->(C->C)->C) a = fc b`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM;
      TAUT `~(a /\ b /\ ~c /\ d) <=> a /\ b /\ d ==> c`]) THEN
    MP_TAC(ISPECL [`fc:C->(C->C)->C`; `tt:C->bool`]
      FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `INFINITE (tt:C->bool)` THEN
    REWRITE_TAC[INFINITE] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `i0 < (p - 1) * e1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "nz" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP (EQT_ELIM th) (ASSUME `(a:C) IN tt`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP (EQT_ELIM th) (ASSUME `(b:C) IN tt`))) THEN
  USE_THEN "fam" (fun th ->
    MP_TAC(MATCH_MP (EQT_ELIM th) (ASSUME `(b:C) IN tt`)) THEN
    MP_TAC(MATCH_MP (EQT_ELIM th) (ASSUME `(a:C) IN tt`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xa" o EQT_INTRO)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "yaf" o EQT_INTRO) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
        (LABEL_TAC "xaf" o EQT_INTRO) (LABEL_TAC "gxa" o EQT_INTRO))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xb" o EQT_INTRO)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "ybf" o EQT_INTRO) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
        (LABEL_TAC "xbf" o EQT_INTRO) (LABEL_TAC "gxb" o EQT_INTRO))))))) THEN
  SUBGOAL_THEN
   `?q:C. q IN ring_carrier c /\ ring_mul c q ((yt:C->C) b) = yt a`
  (X_CHOOSE_THEN `q:C` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_mul c ((yt:C->C) a) (ring_inv c (yt b)):C` THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e1:num`; `z0:C`; `r:num`; `(xt:C->C) a`;
                 `(xt:C->C) b`; `q:C`] PADIC_TAME_PTH_POWER_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_pow c q p) ((xt:C->C) b) = xt a`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(xt:C->C) b = ring_pow c ((yt:C->C) b) p`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `q:C`; `(yt:C->C) b`; `p:num`]
      RING_MUL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "xa" (SUBST1_TAC o EQT_ELIM) THEN
    USE_THEN "xb" (SUBST1_TAC o EQT_ELIM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `i0 + l`)) THEN
    MATCH_MP_TAC PADIC_TAME_TWIST_DIFFERENCE THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `Ou:C->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "tu" (fun th ->
      MP_TAC(MATCH_MP (EQT_ELIM th) (ASSUME `(a:C) IN tt`)) THEN
      MP_TAC(MATCH_MP (EQT_ELIM th) (ASSUME `(b:C) IN tt`))) THEN
    USE_THEN "td" (MP_TAC o SPECL [`a:C`; `b:C`] o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  USE_THEN "rt" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':C->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "agree" o EQT_INTRO))) THEN
  SUBGOAL_THEN
   `(t:C->C)((yt:C->C) a) = r' (yt a) /\ t (yt b) = r' (yt b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "agree" (MATCH_MP_TAC o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:C->C` THEN STRIP_TAC THENL
     [USE_THEN "yaf" (MATCH_MP_TAC o EQT_ELIM);
      USE_THEN "ybf" (MATCH_MP_TAC o EQT_ELIM)] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fp" (MP_TAC o SPEC `u:C->C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "pa" (fun th ->
    MP_TAC(MATCH_MP (EQT_ELIM th)
      (CONJ (ASSUME `(b:C) IN tt`) (ASSUME `(r':C->C) IN R`))) THEN
    MP_TAC(MATCH_MP (EQT_ELIM th)
      (CONJ (ASSUME `(a:C) IN tt`) (ASSUME `(r':C->C) IN R`)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "za" o EQT_INTRO) (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zb" o EQT_INTRO)
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o C AP_THM `r':C->C` o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `fc:C->(C->C)->C`)) (concl th))) THEN
  USE_THEN "ffdef" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "zeq" o EQT_INTRO) THEN
  SUBGOAL_THEN
   `ring_mul c ((r':C->C)((yt:C->C) b)) (ring_inv c (yt b)) IN ring_carrier c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c q ((r':C->C)((yt:C->C) b)) = r' (yt a)`
  ASSUME_TAC THENL
   [USE_THEN "zb" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(EQT_ELIM th)]) THEN
    USE_THEN "za" (SUBST1_TAC o SYM o EQT_ELIM) THEN
    USE_THEN "zeq" (SUBST1_TAC o EQT_ELIM) THEN
    UNDISCH_TAC `ring_mul c q ((yt:C->C) b) = yt a` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_mul c ((r':C->C)((yt:C->C) b)) (ring_inv c (yt b)) IN
       ring_carrier c`;
      `(q:C) IN ring_carrier c`; `(yt:C->C) b IN ring_carrier c`] THEN
    SPEC_TAC(`ring_mul c ((r':C->C)((yt:C->C) b)) (ring_inv c (yt b))`,
             `z:C`) THEN
    SPEC_TAC(`(yt:C->C) b`,`v:C`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) q IN ring_carrier c` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `c:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`c:C ring`; `(r':C->C)((yt:C->C) b)`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(SPECL [`q:C`; `(yt:C->C) b`] (MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The coordinates of an element of the tame integers of absolute value      *)
(* |z0|^i0, i0 < e: the coefficient at i0 is a unit and the coefficients     *)
(* below i0 have absolute value below 1.                                     *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_COORDINATES_LEVEL = prove
 (`!p (c:C ring) h g k z0 Ou w i0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        (!j. j < k ==> w j IN Ou) /\ i0 < k /\
        g(ring_sum c {j | j < k} (\j. ring_mul c (w j) (ring_pow c z0 j))) =
        g z0 pow i0
        ==> g(w i0) = &1 /\ (!j. j < i0 ==> g(w j) < &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ouq" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "gs" o EQT_INTRO)))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "gpk" o EQT_INTRO) (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`; `Ou:C->bool`;
                 `{x:C | x IN ring_carrier c /\ g x <= &1 /\
               !t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t x = x}`]
    PADIC_TAME_INTEGERS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "bd" o EQT_INTRO o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!x:C. x IN Ou
          ==> x IN ring_carrier c /\ g x <= &1 /\
              (g x < &1 ==> g x <= g z0 pow k)`
  (LABEL_TAC "ouv") THENL
   [X_GEN_TAC `x:C` THEN USE_THEN "ouq" (SUBST1_TAC o EQT_ELIM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN USE_THEN "gpk" (SUBST1_TAC o EQT_ELIM) THEN
    MATCH_MP_TAC PADIC_INERTIA_FIXED_NONUNIT_VALUE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < k
        ==> (w:num->C) j IN ring_carrier c /\ g(w j) <= &1 /\
            (g(w j) < &1 ==> g(w j) <= g z0 pow k) /\
            g(ring_mul c (w j) (ring_pow c z0 j)) = g(w j) * g z0 pow j /\
            g(ring_mul c (w j) (ring_pow c z0 j)) <= g z0 pow i0`
  (LABEL_TAC "wj" o EQT_INTRO) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "ouv" (MP_TAC o SPEC `(w:num->C) j`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW] THEN
    USE_THEN "bd" (MP_TAC o SPECL [`w:num->C`; `j:num`] o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "gs" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "wj" (MP_TAC o SPEC `j:num` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      ASSUME_TAC(el 1 ths) THEN
      ASSUME_TAC(GEN_REWRITE_RULE LAND_CONV [el 3 ths] (el 4 ths))) THEN
    REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:C->real)(w(j:num)) = &1` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&1 * (g:C->real) z0 pow j <= g z0 pow i0` THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_POW_MONO_INV_LE_EQ] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "low")] THEN
  USE_THEN "wj" (MP_TAC o SPEC `i0:num` o EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ ~(x < &1) ==> x = &1`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:C->real)
      (ring_sum c {j | j < k} (\j. ring_mul c (w j) (ring_pow c z0 j))) <=
    g z0 pow (i0 + 1)`
  MP_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "wj" (MP_TAC o SPEC `j:num` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
       (K ALL_TAC))))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    SUBGOAL_THEN `&0 <= (g:C->real)(w(j:num)) /\ &0 <= g(z0:C)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `j <= i0` THENL
     [SUBGOAL_THEN `(g:C->real)(w(j:num)) < &1` ASSUME_TAC THENL
       [ASM_CASES_TAC `j:num = i0` THENL
         [ASM_REWRITE_TAC[];
          USE_THEN "low" MATCH_MP_TAC THEN ASM_ARITH_TAC];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `(g:C->real) z0 pow k * &1` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE; REAL_LT_IMP_LE];
        REWRITE_TAC[REAL_MUL_RID] THEN
        ASM_SIMP_TAC[REAL_POW_MONO_INV_LE_EQ] THEN ASM_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_MONO_INV_LE_EQ] THEN
      ASM_ARITH_TAC];
    USE_THEN "gs" (SUBST1_TAC o EQT_ELIM) THEN
    ASM_SIMP_TAC[REAL_POW_MONO_INV_LE_EQ] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Quotients in a field: existence, and a quotient of two elements fixed by  *)
(* a ring endomorphism is fixed.                                             *)
(* ------------------------------------------------------------------------- *)

let FIELD_QUOTIENT_EXISTS_ALT = prove
 (`!(c:A ring) a b.
        field c /\ a IN ring_carrier c /\ b IN ring_carrier c /\
        ~(b = ring_0 c)
        ==> ?q. q IN ring_carrier c /\ ring_mul c q b = a`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_mul c a (ring_inv c b):A` THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL; FIELD_MUL_LINV;
               RING_MUL_RID]);;

let FIELD_QUOTIENT_FIXED = prove
 (`!(c:A ring) t a b q.
        field c /\ ring_homomorphism (c,c) t /\
        a IN ring_carrier c /\ b IN ring_carrier c /\ q IN ring_carrier c /\
        ~(b = ring_0 c) /\ t a = a /\ t b = b /\ ring_mul c q b = a
        ==> t q = q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(t:A->A) q IN ring_carrier c` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `c:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`c:A ring`; `b:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(SPECL [`q:A`; `b:A`] (MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism (c,c) (t:A->A)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Moving a constant into the first coefficient of a sum of powers.          *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_SHIFT_FIRST = prove
 (`!(r:A ring) n w c0 y.
        ~(n = 0) /\ c0 IN ring_carrier r /\ y IN ring_carrier r /\
        (!j. j < n ==> w j IN ring_carrier r)
        ==> ring_sum r {j | j < n}
              (\j. ring_mul r (if j = 0 then ring_add r (w 0) c0 else w j)
                              (ring_pow r y j)) =
            ring_add r
             (ring_sum r {j | j < n}
               (\j. ring_mul r (w j) (ring_pow r y j))) c0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {j | j < n}
     (\j. ring_add r (ring_mul r ((w:num->A) j) (ring_pow r y j))
                     (if j = 0 then c0 else ring_0 r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RING_POW_0; RING_MUL_RID; RING_ADD; LT_NZ];
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL; RING_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\j:num. ring_mul r ((w:num->A) j) (ring_pow r y j)`;
    `\j:num. if j = 0 then (c0:A) else ring_0 r`; `{j:num | j < n}`]
   RING_SUM_ADD) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of a p-th power: for y fixed by the inertia elements that   *)
(* fix z0 and the points, with y^p in the tame field of absolute value       *)
(* |z0|^n, p divides n. Otherwise a power of y divided by a power of z0      *)
(* would have a p-th power of absolute value |z0|, against the key lemma.    *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_KUMMER_VALUATION_NAT = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i e1 z0 y n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides e1) /\ 2 < (p - 1) * e1 /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        y IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t(ring_pow c y p) = ring_pow c y p) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y) /\
        g(ring_pow c y p) = g z0 pow n
        ==> p divides n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ypf" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "yfix" o EQT_INTRO)
   (LABEL_TAC "gy" o EQT_INTRO)))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] TAME_LEVEL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x m. n * x = p * m + 1`
  (X_CHOOSE_THEN `xx:num` (X_CHOOSE_THEN `mm:num` ASSUME_TAC)) THENL
   [MP_TAC(SPECL [`n:num`; `p:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(p divides 0)` THEN
      REWRITE_TAC[DIVIDES_0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dv:num` (X_CHOOSE_THEN `xx:num`
     (X_CHOOSE_THEN `mm:num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`xx:num`; `mm:num`] THEN
    FIRST_ASSUM(MP_TAC o SPEC `dv:num` o CONJUNCT2 o
      GEN_REWRITE_RULE I [prime]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [ASM_REWRITE_TAC[];
      UNDISCH_TAC `~(p divides n)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`]
    PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ABBREV_TAC
   `Ou = {x:C | x IN ring_carrier c /\ g x <= &1 /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1)
                  ==> t x = x}` THEN
  ABBREV_TAC
   `Om = {x:C | x IN ring_carrier c /\ g x <= &1 /\
                   !t. t IN group_carrier
                             (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t x = x}` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gal" o EQT_INTRO o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?zm:C. zm IN ring_carrier c /\ ~(zm = ring_0 c) /\
           g zm = g z0 pow mm /\
           (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                t z0 = z0
                ==> t zm = zm)`
  (X_CHOOSE_THEN `zm:C` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "zzf" o EQT_INTRO))))) THENL
   [EXISTS_TAC `ring_pow c z0 mm:C` THEN
    ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW] THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      ASM_SIMP_TAC[REAL_POW_LT];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`z0:C`; `mm:num`] o
        MATCH_MP RING_HOMOMORPHISM_POW o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y2 yq:C.
        y2 IN ring_carrier c /\ yq IN ring_carrier c /\
        ring_pow c y2 p = yq /\ g yq = g z0 pow (p * mm + 1) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> ring_homomorphism (c,c) t /\ t yq = yq) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                        (hs:(num->int->bool)->B,
                         h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y2 = y2)`
  (X_CHOOSE_THEN `y2:C` (X_CHOOSE_THEN `yq:C` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (LABEL_TAC "yqf" o EQT_INTRO) (LABEL_TAC "y2f" o EQT_INTRO)))))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_pow c y xx:C`; `ring_pow c (ring_pow c y p) xx:C`] THEN
    ASM_SIMP_TAC[RING_POW] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC MULT_SYM;
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c y p:C`; `xx:num`]
        ABSOLUTE_VALUE_POW) THEN
      ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "gy" (SUBST1_TAC o EQT_ELIM) THEN
      ASM_REWRITE_TAC[REAL_POW_POW];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`ring_pow c y p:C`; `xx:num`]
       (MATCH_MP RING_HOMOMORPHISM_POW
         (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
      USE_THEN "ypf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_POW];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(SPECL [`y:C`; `xx:num`]
       (MATCH_MP RING_HOMOMORPHISM_POW
         (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
      USE_THEN "yfix" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `y2:C`; `zm:C`] FIELD_QUOTIENT_EXISTS_ALT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                   (hs:(num->int->bool)->B,
                    h o padic_integer_inclusion p)
             ==> hopf_point_action s t q = q)
        ==> t (q2:C) = q2`
  (LABEL_TAC "q2f" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC FIELD_QUOTIENT_FIXED THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `y2:C`; `zm:C`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "yqf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN CONJ_TAC THENL
     [USE_THEN "y2f" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      USE_THEN "zzf" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c zm p IN ring_carrier c /\ ~(ring_pow c zm p:C = ring_0 c) /\
    g(ring_pow c zm p) = g z0 pow (mm * p) /\
    ring_mul c (ring_pow c q2 p) (ring_pow c zm p) = yq`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; REAL_POW_POW;
                 GSYM RING_MUL_POW] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW; REAL_POW_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  ABBREV_TAC `x2:C = ring_pow c q2 p` THEN
  SUBGOAL_THEN `(x2:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "x2" THEN MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> t (x2:C) = x2`
  (LABEL_TAC "x2f" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "yqf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC FIELD_QUOTIENT_FIXED THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `yq:C`; `ring_pow c zm p:C`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`zm:C`; `p:num`] (MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    USE_THEN "zzf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) x2 = g z0 pow 1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `(g:C->real) z0 pow (mm * p)` THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ] THEN
    MP_TAC(AP_TERM `g:C->real`
     (ASSUME `ring_mul c x2 (ring_pow c zm p):C = yq`)) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x2:C) IN Om` ASSUME_TAC THENL
   [EXPAND_TAC "Om" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "x2f" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[REAL_POW_1] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`; `Ou:C->bool`;
                 `Om:C->bool`] PADIC_TAME_INTEGERS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x2:C` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "x2w" o EQT_INTRO))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`; `Ou:C->bool`;
                 `w:num->C`; `1`] PADIC_TAME_COORDINATES_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "x2w" (fun th -> REWRITE_TAC[GSYM(EQT_ELIM th)]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `e1:num`; `z0:C`; `Ou:C->bool`; `w:num->C`; `1`;
                 `1`; `p * e1 - 1`; `q2:C`] FLAT_POINTS_KUMMER_KEY) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "x2w" (fun th -> REWRITE_TAC[GSYM(EQT_ELIM th)]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "q2f" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[DIVIDES_ONE] THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP (ARITH_RULE `0 < j /\ j < 1 ==> F`) th)) THEN
    REWRITE_TAC[];
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer level for an integral valuation: y fixed by the inertia        *)
(* elements that fix z0 and the points, y^p in the tame field of absolute    *)
(* value |z0|^n. Then y^p = a b^p with a, b in the tame field and            *)
(* |a - 1| <= |z0|^(e - 1): n = p m, y^p / z0^(p m) is a unit, a p-th power  *)
(* times a unit that is in the top level (a p-th power), of exact level at   *)
(* least e - 1, or of a lower exact level prime to p, which the key lemma    *)
(* excludes.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_KUMMER_LEVEL_NAT = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i e1 z0 y n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides e1) /\ 2 < (p - 1) * e1 /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        y IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t(ring_pow c y p) = ring_pow c y p) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y) /\
        g(ring_pow c y p) = g z0 pow n
        ==> ?a b. a IN ring_carrier c /\ b IN ring_carrier c /\
                  ~(b = ring_0 c) /\
                  (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t a = a /\ t b = b) /\
                  g(ring_sub c a (ring_1 c)) <=
                  g z0 pow ((p - 1) * e1 - 1) /\
                  ring_pow c y p = ring_mul c a (ring_pow c b p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ypf" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "yfix" o EQT_INTRO)
   (LABEL_TAC "gy" o EQT_INTRO)))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] TAME_LEVEL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pe" o EQT_INTRO)
     (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `e1:num`; `z0:C`; `y:C`; `n:num`]
    FLAT_POINTS_KUMMER_VALUATION_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`]
    PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ABBREV_TAC
   `Ou = {x:C | x IN ring_carrier c /\ g x <= &1 /\
              !t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1)
                  ==> t x = x}` THEN
  ABBREV_TAC
   `Om = {x:C | x IN ring_carrier c /\ g x <= &1 /\
                   !t. t IN group_carrier
                             (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t x = x}` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gal" o EQT_INTRO o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?zm:C. zm IN ring_carrier c /\ ~(zm = ring_0 c) /\
           g zm = g z0 pow mm /\
           (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                t z0 = z0
                ==> t zm = zm)`
  (X_CHOOSE_THEN `zm:C` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "zzf" o EQT_INTRO))))) THENL
   [EXISTS_TAC `ring_pow c z0 mm:C` THEN
    ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW] THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      ASM_SIMP_TAC[REAL_POW_LT];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`z0:C`; `mm:num`] o
        MATCH_MP RING_HOMOMORPHISM_POW o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `y:C`; `zm:C`] FIELD_QUOTIENT_EXISTS_ALT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q3:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                   (hs:(num->int->bool)->B,
                    h o padic_integer_inclusion p)
             ==> hopf_point_action s t q = q)
        ==> t (q3:C) = q3`
  (LABEL_TAC "q3f" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC FIELD_QUOTIENT_FIXED THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `y:C`; `zm:C`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN CONJ_TAC THENL
     [USE_THEN "yfix" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      USE_THEN "zzf" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c zm p IN ring_carrier c /\ ~(ring_pow c zm p:C = ring_0 c) /\
    g(ring_pow c zm p) = g z0 pow (mm * p) /\
    ring_mul c (ring_pow c q3 p) (ring_pow c zm p) = ring_pow c y p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; REAL_POW_POW;
                 GSYM RING_MUL_POW] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW; REAL_POW_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  ABBREV_TAC `u:C = ring_pow c q3 p` THEN
  ABBREV_TAC `yp:C = ring_pow c y p` THEN
  SUBGOAL_THEN `(u:C) IN ring_carrier c /\ (yp:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "yp"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> ring_homomorphism (c,c) t /\ t (u:C) = u`
  (LABEL_TAC "uf" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_QUOTIENT_FIXED THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `yp:C`; `ring_pow c zm p:C`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "ypf" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`zm:C`; `p:num`] (MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
      USE_THEN "zzf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) u = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `(g:C->real) z0 pow (mm * p)` THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ; REAL_MUL_LID] THEN
    MP_TAC(AP_TERM `g:C->real`
     (ASSUME `ring_mul c u (ring_pow c zm p):C = yp`)) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "gy" (SUBST1_TAC o EQT_ELIM) THEN
    AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN Om <=>
          x IN ring_carrier c /\ g x <= &1 /\
          (!t. t IN group_carrier
                     (galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0
               ==> t x = x)`
  (LABEL_TAC "omd" o EQT_INTRO) THENL
   [EXPAND_TAC "Om" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`;
                 `{x:C | x IN ring_carrier c /\
               !t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t x = x}`;
                 `Om:C->bool`]
    PADIC_TAME_FIELD_LEVELS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Mf = {x:C | x IN ring_carrier c /\
                   !t. t IN group_carrier
                             (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t x = x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "omm" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "vg" o EQT_INTRO) (CONJUNCTS_THEN2
     (LABEL_TAC "units" o EQT_INTRO)
     (X_CHOOSE_THEN `m:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
         (LABEL_TAC "mm" o EQT_INTRO)
         (CONJUNCTS_THEN2 (LABEL_TAC "pu" o EQT_INTRO)
           (K ALL_TAC)))))))))))))))))) THEN
  SUBGOAL_THEN
   `!x:C. x IN Mf <=>
          x IN ring_carrier c /\
          (!t. t IN group_carrier
                     (galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0
               ==> t x = x)`
  (LABEL_TAC "mfm" o EQT_INTRO) THENL
   [EXPAND_TAC "Mf" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (Om:C->bool)) = Om`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:C) IN Mf` ASSUME_TAC THENL
   [USE_THEN "mfm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "uf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:C. a IN Om
          ==> ?b. b IN Om /\ ring_sub c (ring_pow c b p) a IN m`
  (LABEL_TAC "resp" o EQT_INTRO) THENL
   [X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    USE_THEN "omm" (MP_TAC o SPEC `a:C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "mfm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))
      ASSUME_TAC) THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `a:C`] PADIC_UNIT_BALL_RESIDUE_PTH_POWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:C` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `z:C`]
      PADIC_REPRESENTATIVES_INERTIA_FIXED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "zf" o EQT_INTRO))) THEN
    SUBGOAL_THEN `(z:C) IN Om` ASSUME_TAC THENL
     [USE_THEN "omd" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "zf" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `z:C` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub c (ring_pow c z p) a:C IN Om` MP_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[IN_SUBRING_POW];
      ALL_TAC] THEN
    USE_THEN "omm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    USE_THEN "mm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c z p:C`; `a:C`]
      ABSOLUTE_VALUE_SUB) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (Om:C->bool)`; `m:C->bool`; `p:num`;
                 `(p - 1) * e1`; `u:C`] DVR_UNIT_PRIME_POW_TIMES_LEVEL) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "units" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "units" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
  USE_THEN "pu" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:C` (X_CHOOSE_THEN `v:C`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "uyv" o EQT_INTRO) MP_TAC)))) THEN
  SUBGOAL_THEN
   `(y0:C) IN ring_carrier c /\ ~(y0 = ring_0 c) /\
    (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
         (!y. y IN ring_carrier c /\ g y <= &1
              ==> g(ring_sub c (t y) y) < &1) /\
         t z0 = z0
         ==> t y0 = y0)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "y0f" o EQT_INTRO))) THENL
   [UNDISCH_TAC `(y0:C) IN Mf` THEN
    USE_THEN "mfm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(g:C->real)(ring_0 c) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c y0 p IN ring_carrier c /\ ~(ring_pow c y0 p:C = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW; REAL_POW_ONE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dj") THEN
  SUBGOAL_THEN `(v:C) IN Mf /\ g v = &1` STRIP_ASSUME_TAC THENL
   [USE_THEN "dj" (DISJ_CASES_THEN2 (MP_TAC o SPEC `0`)
     (X_CHOOSE_THEN `l0:num` (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)))
    THEN REWRITE_TAC[MULT_CLAUSES; LE_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:C) IN ring_carrier c /\
    (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
         (!y. y IN ring_carrier c /\ g y <= &1
              ==> g(ring_sub c (t y) y) < &1) /\
         t z0 = z0
         ==> t v = v)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vf" o EQT_INTRO)) THENL
   [UNDISCH_TAC `(v:C) IN Mf` THEN
    USE_THEN "mfm" (fun th -> REWRITE_TAC[EQT_ELIM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_mul c (ring_pow c y0 p) v) (ring_pow c zm p):C = yp`
  (LABEL_TAC "yeq" o EQT_INTRO) THENL
   [USE_THEN "uyv" (fun th -> REWRITE_TAC[GSYM(EQT_ELIM th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:C. b IN ring_carrier c /\
          (?a. a IN ring_carrier c /\ yp = ring_mul c a (ring_pow c b p))
          ==> ~(b = ring_0 c)`
  (LABEL_TAC "bnz" o EQT_INTRO) THENL
   [X_GEN_TAC `b:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:C`
      STRIP_ASSUME_TAC)) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "gy" (MP_TAC o EQT_ELIM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `yp:C`)) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO; ABSOLUTE_VALUE_0;
                 ARITH_RULE `2 <= p ==> ~(p = 0)`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&0 = x)`) THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> ring_homomorphism (c,c) t /\ t (y0:C) = y0 /\ t (zm:C) = zm /\
            t (v:C) = v /\ t (ring_1 c) = ring_1 c`
  (LABEL_TAC "tf" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_1] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "y0f" (MATCH_MP_TAC o EQT_ELIM);
      USE_THEN "zzf" (MATCH_MP_TAC o EQT_ELIM);
      USE_THEN "vf" (MATCH_MP_TAC o EQT_ELIM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:C.
        a IN ring_carrier c /\ b IN ring_carrier c /\
        yp = ring_mul c a (ring_pow c b p) /\
        g(ring_sub c a (ring_1 c)) <= g z0 pow ((p - 1) * e1 - 1) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t a = a /\ t b = b)
        ==> ?a b. a IN ring_carrier c /\ b IN ring_carrier c /\
                  ~(b = ring_0 c) /\
                  (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t a = a /\ t b = b) /\
                  g(ring_sub c a (ring_1 c)) <=
                  g z0 pow ((p - 1) * e1 - 1) /\
                  yp = ring_mul c a (ring_pow c b p)`
  (LABEL_TAC "fin" o EQT_INTRO) THENL
   [MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:C`; `b:C`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bnz" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (zm:C) p IN ring_carrier c /\
    ring_pow c (y0:C) p IN ring_carrier c`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  USE_THEN "dj" (DISJ_CASES_THEN2 (MP_TAC o SPEC `p * e1`)
   (X_CHOOSE_THEN `lv:num` STRIP_ASSUME_TAC)) THENL
   [ANTS_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `a:num = b ==> a <= b`) THEN
      REWRITE_TAC[MULT_AC];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e1:num`; `z0:C`; `v:C`]
      PADIC_TAME_TOP_UNITS_PTH_POWERS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y4:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "y4f" o EQT_INTRO)
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
    USE_THEN "fin" (MATCH_MP_TAC o EQT_ELIM) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 c:C`; `ring_mul c y0 (ring_mul c y4 zm):C`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_MUL_POW; RING_MUL_LID; RING_POW;
                 RING_SUB_REFL; ABSOLUTE_VALUE_0; REAL_POW_LE;
                 REAL_LT_IMP_LE] THEN
    CONJ_TAC THENL
     [USE_THEN "yeq" (SUBST1_TAC o SYM o EQT_ELIM) THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL; RING_POW];
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      USE_THEN "tf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "y4f" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        ASM_SIMP_TAC[th; RING_MUL])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c v (ring_1 c)) <= g z0 pow lv /\
    ~(g(ring_sub c v (ring_1 c)) <= g z0 pow (lv + 1))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p - 1) * e1 - 1 <= lv` THENL
   [USE_THEN "fin" (MATCH_MP_TAC o EQT_ELIM) THEN
    MAP_EVERY EXISTS_TAC [`v:C`; `ring_mul c y0 zm:C`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_POW] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "yeq" (SUBST1_TAC o SYM o EQT_ELIM) THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_pow c zm p:C IN ring_carrier c`;
        `ring_pow c y0 p:C IN ring_carrier c`;
        `(v:C) IN ring_carrier c`] THEN
      SPEC_TAC(`ring_pow c zm p:C`,`z1:C`) THEN
      SPEC_TAC(`ring_pow c y0 p:C`,`z2:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      TRANS_TAC REAL_LE_TRANS `(g:C->real) z0 pow lv` THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_POW_MONO_INV_LE_EQ];
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      USE_THEN "tf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `lv + 1 < (p - 1) * e1 /\ ~(lv = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(p divides 0)` THEN
      REWRITE_TAC[DIVIDES_0]];
    ALL_TAC] THEN
  ABBREV_TAC `dv:C = ring_sub c v (ring_1 c)` THEN
  SUBGOAL_THEN `(dv:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "dv" THEN MATCH_MP_TAC RING_SUB THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> t (dv:C) = dv`
  (LABEL_TAC "ddf" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "tf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`v:C`; `ring_1 c:C`] (MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dv:C) IN Mf /\ ~(dv = ring_0 c)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "mfm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((g:C->real)(ring_0 c) <= g z0 pow (lv + 1))` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_POW_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) dv = g z0 pow lv` ASSUME_TAC THENL
   [USE_THEN "vg" (MP_TAC o SPEC `dv:C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n':int` (fun th ->
      SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
    SUBGOAL_THEN `n':int = &lv` (fun th -> REWRITE_TAC[th; REAL_ZPOW_NUM])
    THEN
    UNDISCH_TAC `~((g:C->real) z0 zpow n' <= g z0 pow (lv + 1))` THEN
    UNDISCH_TAC `(g:C->real) z0 zpow n' <= g z0 pow lv` THEN
    REWRITE_TAC[GSYM REAL_ZPOW_NUM] THEN
    ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(dv:C) IN Om` ASSUME_TAC THENL
   [USE_THEN "omm" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_POW_1_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`; `Ou:C->bool`;
                 `Om:C->bool`] PADIC_TAME_INTEGERS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `dv:C` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:num->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ddw" o EQT_INTRO))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`; `Ou:C->bool`;
                 `w0:num->C`; `lv:num`] PADIC_TAME_COORDINATES_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "ddw" (fun th -> REWRITE_TAC[GSYM(EQT_ELIM th)]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `(Ou:C->bool) subring_of c` ASSUME_TAC THENL
   [EXPAND_TAC "Ou" THEN
    MATCH_MP_TAC GALOIS_FIXED_UNIT_BALL_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Ou ==> x IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "Ou" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:num->C. !j. w j = if j = 0 then ring_add c (w0 0) (ring_1 c)
                         else w0 j`
  (X_CHOOSE_THEN `w:num->C` (LABEL_TAC "wdef" o EQT_INTRO)) THENL
   [EXISTS_TAC
     `\j:num. if j = 0 then ring_add c ((w0:num->C) 0) (ring_1 c)
              else w0 j` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j < (p - 1) * e1 ==> (w:num->C) j IN Ou) /\
    g(w(lv:num)) = &1 /\
    (!j. 0 < j /\ j < lv ==> g((w:num->C) j) < &1) /\
    ring_sum c {j | j < (p - 1) * e1}
      (\j. ring_mul c (w j) (ring_pow c z0 j)) = v`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "wdef" (fun th -> REWRITE_TAC[EQT_ELIM th]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
      ASM_SIMP_TAC[IN_SUBRING_1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `0 < j ==> ~(j = 0)`];
      MP_TAC(ISPECL [`c:C ring`; `(p - 1) * e1`; `w0:num->C`;
                     `ring_1 c:C`; `z0:C`] RING_SUM_SHIFT_FIRST) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ddw" (fun th -> REWRITE_TAC[GSYM(EQT_ELIM th)]) THEN
      EXPAND_TAC "dv" THEN
      UNDISCH_TAC `(v:C) IN ring_carrier c` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `q3:C`; `y0:C`] FIELD_QUOTIENT_EXISTS_ALT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q5:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        (!q. q IN hopf_points (padic_integer_ring p,s:B ring,c)
                   (hs:(num->int->bool)->B,
                    h o padic_integer_inclusion p)
             ==> hopf_point_action s t q = q)
        ==> t (q5:C) = q5`
  (LABEL_TAC "q5f" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC FIELD_QUOTIENT_FIXED THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `q3:C`; `y0:C`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN CONJ_TAC THENL
     [USE_THEN "q3f" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
      USE_THEN "y0f" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (q5:C) p = v` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `ring_pow c y0 p:C`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                 GSYM RING_MUL_POW] THEN
    USE_THEN "uyv" (SUBST1_TAC o EQT_ELIM) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p * e1 - (lv + 1) + lv + 1 = p * e1 + 0` ASSUME_TAC THENL
   [USE_THEN "pe" (MP_TAC o EQT_ELIM) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `e1:num`; `z0:C`; `Ou:C->bool`; `w:num->C`;
                 `lv:num`; `0`; `p * e1 - (lv + 1)`; `q5:C`]
    FLAT_POINTS_KUMMER_KEY) THEN
  ASM_REWRITE_TAC[real_pow]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero element of the tame field times a suitable power z0^(N p) has   *)
(* an absolute value |z0|^n with a natural exponent.                         *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_VALUE_SHIFT = prove
 (`!p (c:C ring) h g k z0 x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides k) /\ z0 IN ring_carrier c /\
        ring_pow c z0 k = ring_of_num c p /\
        x IN ring_carrier c /\ ~(x = ring_0 c) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t x = x)
        ==> ?N n. g(ring_mul c x (ring_pow c z0 (N * p))) = g z0 pow n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "xf" o EQT_INTRO))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (MP_TAC o SPEC `x:C`))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:int` ASSUME_TAC) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
   (SPEC `nn:int` INT_IMAGE) THENL
   [MAP_EVERY EXISTS_TAC [`0`; `m:num`] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; MULT_CLAUSES; RING_POW_0;
                 ABSOLUTE_VALUE_1; RING_1; REAL_MUL_RID; REAL_ZPOW_NUM];
    MAP_EVERY EXISTS_TAC [`m:num`; `(p - 1) * m`] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW] THEN
    REWRITE_TAC[REAL_ZPOW_POW] THEN
    SUBGOAL_THEN `m * p = m + (p - 1) * m` SUBST1_TAC THENL
     [SUBGOAL_THEN `p = 1 + (p - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC MULT_SYM;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ADD] THEN
    MATCH_MP_TAC(REAL_FIELD `~(a = &0) ==> inv a * (a * b) = b`) THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The shift to a natural exponent: for y <> 0 fixed by the inertia elements *)
(* that fix z0 and the points, with y^p in the tame field, a power zn of z0  *)
(* such that y1 = y zn has |y1^p| = |z0|^n with a natural number n; y1 has   *)
(* the properties of y.                                                      *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_KUMMER_SHIFT = prove
 (`!p (c:C ring) h g (s:B ring) hs e1 z0 y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e1) /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        y IN ring_carrier c /\ ~(y = ring_0 c) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t(ring_pow c y p) = ring_pow c y p) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y)
        ==> ?zn y1 n.
              zn IN ring_carrier c /\ ~(zn = ring_0 c) /\
              (!t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t zn = zn) /\
              (?N. g zn = g z0 pow N) /\
              y1 IN ring_carrier c /\ ring_mul c y zn = y1 /\
              (!t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0 /\
                   (!q. q IN hopf_points (padic_integer_ring p,s,c)
                              (hs,h o padic_integer_inclusion p)
                        ==> hopf_point_action s t q = q)
                   ==> t y1 = y1) /\
              (!t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t(ring_pow c y1 p) = ring_pow c y1 p) /\
              g(ring_pow c y1 p) = g z0 pow n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ypf" o EQT_INTRO)
   (LABEL_TAC "yfix" o EQT_INTRO)))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] TAME_LEVEL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`]
    PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gal" o EQT_INTRO o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_pow c (y:C) p IN ring_carrier c /\ ~(ring_pow c y p = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`; `ring_pow c y p:C`]
    PADIC_TAME_VALUE_SHIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `n:num`
    (LABEL_TAC "gs" o EQT_INTRO))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow c z0 N:C`; `ring_mul c y (ring_pow c z0 N):C`; `n:num`] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> ring_homomorphism (c,c) t /\
            t (ring_pow (c:C ring) z0 N) = ring_pow c z0 N /\
            t (ring_pow c (ring_pow c z0 N) p) =
            ring_pow c (ring_pow c z0 N) p`
  (LABEL_TAC "tz" o EQT_INTRO) THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "tz" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_POW];
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "tz" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "yfix" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`y:C`; `ring_pow c z0 N:C`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_SIMP_TAC[RING_POW];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "tz" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "ypf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
    MP_TAC(SPECL [`ring_pow c y p:C`; `ring_pow c (ring_pow c z0 N) p:C`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (c,c) (t:C->C)`))) THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    USE_THEN "gs" (ACCEPT_TAC o EQT_ELIM)]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer level at a tame level e = (p - 1) e1 > 2: an element y fixed   *)
(* by the inertia elements that fix z0 and the points, with y^p in the tame  *)
(* field, has y^p = a b^p with a, b in the tame field and                    *)
(* |a - 1| <= |z0|^(e - 1).                                                  *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_KUMMER_LEVEL_TAME = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i e1 z0 y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        ~(p divides e1) /\ 2 < (p - 1) * e1 /\ z0 IN ring_carrier c /\
        ring_pow c z0 ((p - 1) * e1) = ring_of_num c p /\
        y IN ring_carrier c /\ ~(y = ring_0 c) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t(ring_pow c y p) = ring_pow c y p) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y)
        ==> ?a b. a IN ring_carrier c /\ b IN ring_carrier c /\
                  ~(b = ring_0 c) /\
                  (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t a = a /\ t b = b) /\
                  g(ring_sub c a (ring_1 c)) <=
                  g z0 pow ((p - 1) * e1 - 1) /\
                  ring_pow c y p = ring_mul c a (ring_pow c b p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ypf" o EQT_INTRO)
   (LABEL_TAC "yfix" o EQT_INTRO)))))))))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o end_itlist CONJ o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_COMPOSE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gal" o EQT_INTRO o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(p - 1) * e1`; `z0:C`]
    PADIC_TAME_VALUE_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `e1:num`] TAME_LEVEL_ARITH) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `e1:num`; `z0:C`; `y:C`] FLAT_POINTS_KUMMER_SHIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zn:C` (X_CHOOSE_THEN `y1:C`
   (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "znf" o EQT_INTRO) (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `N:num` ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (LABEL_TAC "y1f" o EQT_INTRO) (CONJUNCTS_THEN2
         (LABEL_TAC "y1pf" o EQT_INTRO)
         (LABEL_TAC "gy1" o EQT_INTRO)))))))))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `e1:num`; `z0:C`; `y1:C`; `n:num`]
    FLAT_POINTS_KUMMER_LEVEL_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b1:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "abf" o EQT_INTRO) (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "eq1" o EQT_INTRO)))))))) THEN
  MP_TAC(ISPECL [`c:C ring`; `b1:C`; `zn:C`] FIELD_QUOTIENT_EXISTS_ALT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_pow c (zn:C) p IN ring_carrier c /\ ~(ring_pow c zn p = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:C`; `b:C`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul c (ring_0 c) zn:C = b1` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "abf" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_QUOTIENT_FIXED THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `b1:C`; `zn:C`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "gal" (MP_TAC o SPEC `t:C->C` o EQT_ELIM) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      USE_THEN "znf" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `ring_pow c zn p:C`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_MUL;
                 GSYM RING_MUL_ASSOC; GSYM RING_MUL_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The level p^2 - 1 = (p - 1) (p + 1).                                      *)
(* ------------------------------------------------------------------------- *)

let PRIME_SQUARE_LEVEL_ARITH = prove
 (`!p. prime p
       ==> ~(p divides (p + 1)) /\ 2 < (p - 1) * (p + 1) /\
           (p - 1) * (p + 1) = p EXP 2 - 1`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p:num`; `1`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; DIVIDES_ONE] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(ARITH_RULE `1 * 3 <= x ==> 2 < x`) THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `?q. p = q + 1` (X_CHOOSE_THEN `q:num` SUBST1_TAC) THENL
     [EXISTS_TAC `p - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_2; ADD_SUB] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer level at the level p^2 - 1.                                    *)
(* ------------------------------------------------------------------------- *)

let FLAT_POINTS_KUMMER_LEVEL = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i z0 y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        z0 IN ring_carrier c /\
        ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p /\
        y IN ring_carrier c /\ ~(y = ring_0 c) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t(ring_pow c y p) = ring_pow c y p) /\
        (!t. t IN group_carrier
                   (galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0 /\
             (!q. q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q)
             ==> t y = y)
        ==> ?a b. a IN ring_carrier c /\ b IN ring_carrier c /\
                  ~(b = ring_0 c) /\
                  (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t a = a /\ t b = b) /\
                  g(ring_sub c a (ring_1 c)) <=
                  g z0 pow (p EXP 2 - 2) /\
                  ring_pow c y p = ring_mul c a (ring_pow c b p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kill" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ypf" o EQT_INTRO)
   (LABEL_TAC "yfix" o EQT_INTRO)))))))))))))))) THEN
  MP_TAC(SPEC `p:num` PRIME_SQUARE_LEVEL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `p + 1`; `z0:C`; `y:C`]
    FLAT_POINTS_KUMMER_LEVEL_TAME) THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n - 1) - 1 = n - 2`]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of such a y lies in the value group of the tame field.      *)
(* ------------------------------------------------------------------------- *)

the_interface := flat_points_ramification_saved_interface;;
type_invention_error := flat_points_ramification_saved_tie;;
