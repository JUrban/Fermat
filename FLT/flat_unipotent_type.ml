(* ========================================================================= *)
(* The inertia type of a plane with a unipotent flat model and cyclotomic    *)
(* determinant, on the p-adic side.                                          *)
(*                                                                           *)
(* Setting: c an algebraically closed field algebraic over Q_p through h, av *)
(* an absolute value whose unit ball is the integral closure of Z_p, p odd,  *)
(* k a finite field of characteristic p, V = k^2 with a k-linear action act  *)
(* of G = Gal(c/Q_p) of determinant the cyclotomic character, and a finite   *)
(* flat cocommutative Hopf algebra over Z_p with local Cartier dual whose    *)
(* points are V (the antecedents of the flat tangent bound in the unipotent  *)
(* case, with the determinant). Let z0^(p^2 - 1) = p. Then                   *)
(* PADIC_UNIPOTENT_FLAT_INERTIA_TYPE:                                        *)
(*                                                                           *)
(*  (i)   the inertia elements that fix z0 act trivially on V;               *)
(*  (ii)  for sg in the inertia group with sg z0 = a z0 the trace of act sg  *)
(*        is a + a^p and its determinant a^(p + 1) (modulo the maximal       *)
(*        ideal: both are residues of rational integers).                    *)
(*                                                                           *)
(* So the inertia group acts on V through the tame character of level 2,     *)
(* with the characteristic polynomial X^2 - (a + a^p) X + a^(p + 1).         *)
(*                                                                           *)
(* The proof takes a subgroup W of V, stable under the inertia group and     *)
(* simple, which is flat over the inertia-fixed integers and so a line over  *)
(* a finite field Fe on which the inertia group acts by powers of the tame   *)
(* character with Raynaud's exponents (flat_tame_weights_padic.ml). A        *)
(* Frobenius element conjugates the scalar of an inertia element to its p-th *)
(* power, and an element and its conjugates have the same trace and          *)
(* determinant on V; so the scalars are fixed by the square of the Frobenius *)
(* map and Fe has at most p^2 elements. The exponents 0 and (p^f - 1) / (p - *)
(* 1) are excluded by the local Cartier dual, which leaves p^2 elements and  *)
(* the exponents 1 and p (PADIC_UNIPOTENT_FLAT_INERTIA_LINE). No extension   *)
(* of scalars is used.                                                       *)
(*                                                                           *)
(* Contents. General lemmas, algebra: scalars of a field on a group          *)
(* (FIELD_MODULE_SMUL_INJ, FIELD_MODULE_SIMPLE_SCALARS_FROBENIUS,            *)
(* FINITE_FIELD_FROBENIUS_FIXED_CARD_LE), two scalars with one quadratic     *)
(* relation (FIELD_MODULE_QUADRATIC_PAIR, FIELD_MODULE_QUADRATIC_FROBENIUS), *)
(* the plane k^2 (FREE_MODULE_2_TRACE_DET_IN_CARRIER,                        *)
(* FREE_MODULE_2_CAYLEY_HAMILTON_MUL, FREE_MODULE_2_QUADRATIC_CONJUGATE,     *)
(* FREE_MODULE_2_CONJUGATE_SCALARS_FROBENIUS,                                *)
(* FREE_MODULE_2_TRACE_OF_LINE_SCALAR, FREE_MODULE_2_LINE_FIXED_VECTORS),    *)
(* conjugates in a Galois group and powers under an embedding                *)
(* (GALOIS_GROUP_CONJUGATE_ACTION, GALOIS_GROUP_ACTION_INVERSE,              *)
(* RING_MONOMORPHISM_POW_POW_EQ, RING_MONOMORPHISM_FROBENIUS_NORM_TRACE).    *)
(* General lemmas, the p-adic side: a Frobenius element                      *)
(* (PADIC_GALOIS_FROBENIUS_ELEMENT), the tame character                      *)
(* (PADIC_TAME_CHARACTER_FROBENIUS_CONJUGATE,                                *)
(* PADIC_TAME_CHARACTER_POW_CYCLOTOMIC_CHARACTER,                            *)
(* PADIC_UNIT_BALL_COSET_OF_NUM, PADIC_TAME_CHARACTER_SCALAR), the two       *)
(* lemmas against the constant exponents                                     *)
(* (HOPF_MODEL_LOCAL_DUAL_NO_CYCLOTOMIC_ELEMENT,                             *)
(* FLAT_PLANE_LOCAL_DUAL_NO_INERTIA_FIXED_VECTOR), the stable line           *)
(* (FLAT_GALOIS_MODULE_PADIC_STABLE_LINE). Then the structure of the plane   *)
(* and the inertia type.                                                     *)
(* ========================================================================= *)

let flat_unipotent_type_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/flat_tame_weights_padic.ml";;
type_invention_error := false;;
needs "FLT/flatext.ml";;
type_invention_error := true;;

let flat_unipotent_type_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Algebra.                                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A field acting on a group. In a module (M,s) over a field Fq a nonzero    *)
(* element has no scalar torsion (FIELD_MODULE_SMUL_INJ). If a set GI of     *)
(* operators leaves no subgroup of M stable but 1 and M, and every operator  *)
(* acts as a scalar fixed by the m-th power of the Frobenius, then every     *)
(* element of Fq is fixed by it (FIELD_MODULE_SIMPLE_SCALARS_FROBENIUS: the  *)
(* fixed scalars times a nonzero e0 form a stable subgroup), and then Fq has *)
(* at most p^m elements (FINITE_FIELD_FROBENIUS_FIXED_CARD_LE).              *)
(* ------------------------------------------------------------------------- *)

let FIELD_MODULE_SMUL_INJ = prove
 (`!(Fq:F ring) (M:V group) s a b x.
        field Fq /\ module Fq (M,s) /\
        a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
        x IN group_carrier M /\ ~(x = group_id M) /\ s a x = s b x
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~(x:V = group_id M)` THEN REWRITE_TAC[] THEN
  ABBREV_TAC `u = ring_sub Fq (a:F) b` THEN
  SUBGOAL_THEN `(u:F) IN ring_carrier Fq /\ ~(u = ring_0 Fq)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:F->V->V) u x = group_id M` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th]) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(s:F->V->V) (ring_mul Fq (ring_inv Fq u) u) x` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_LINV] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]);
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; RING_INV;
                   MATCH_MP MODULE_SMUL_ID th])]);;

let FIELD_MODULE_SIMPLE_SCALARS_FROBENIUS = prove
 (`!(Fq:F ring) (M:V group) s e0 (GI:T->bool) act m.
        field Fq /\ prime(ring_char Fq) /\ module Fq (M,s) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!U. U subgroup_of M /\
             (!t x. t IN GI /\ x IN U ==> act t x IN U)
             ==> U = {group_id M} \/ U = group_carrier M) /\
        (!t. t IN GI
             ==> ?sc. sc IN ring_carrier Fq /\
                      ring_pow Fq sc (ring_char Fq EXP m) = sc /\
                      !x. x IN group_carrier M ==> act t x = s sc x)
        ==> !a. a IN ring_carrier Fq
                ==> ring_pow Fq a (ring_char Fq EXP m) = a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mod") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "irr")
     (LABEL_TAC "scal"))))))) THEN
  ABBREV_TAC `n = ring_char(Fq:F ring) EXP m` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[EXP_EQ_0] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier Fq /\ y IN ring_carrier Fq
          ==> ring_pow Fq (ring_add Fq x y) n =
              ring_add Fq (ring_pow Fq (x:F) n) (ring_pow Fq y n)`
  (LABEL_TAC "frob") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC FROBENIUS_ADD_POWER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mod" (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL; MODULE_0_SMUL;
    MODULE_NEG_SMUL; MODULE_1_SMUL]) THEN
  ABBREV_TAC
   `U = {(s:F->V->V) a e0 | a | a IN ring_carrier Fq /\
                                ring_pow Fq a n = a}` THEN
  SUBGOAL_THEN `(U:V->bool) subgroup_of M` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      EXISTS_TAC `ring_0 Fq:F` THEN
      ASM_SIMP_TAC[RING_0; RING_POW_ZERO];
      X_GEN_TAC `a:F` THEN DISCH_TAC THEN DISCH_TAC THEN
      EXISTS_TAC `ring_neg Fq a:F` THEN ASM_SIMP_TAC[RING_NEG] THEN
      USE_THEN "frob" (MP_TAC o SPECL [`ring_neg Fq a:F`; `a:F`]) THEN
      MLFW_ASM_SIMP_TAC "frob" [RING_NEG; RING_ADD_LNEG; RING_POW_ZERO] THEN
      DISCH_THEN(MP_TAC o SYM) THEN
      SUBGOAL_THEN `ring_pow Fq (ring_neg Fq a:F) n IN ring_carrier Fq`
      MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_NEG]; ALL_TAC] THEN
      UNDISCH_TAC `(a:F) IN ring_carrier Fq` THEN
      SPEC_TAC(`ring_pow Fq (ring_neg Fq a:F) n`,`b:F`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
      POP_ASSUM MP_TAC THEN RING_TAC;
      X_GEN_TAC `a:F` THEN DISCH_TAC THEN DISCH_TAC THEN
      X_GEN_TAC `b:F` THEN DISCH_TAC THEN DISCH_TAC THEN
      EXISTS_TAC `ring_add Fq a b:F` THEN ASM_SIMP_TAC[RING_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. (t:T) IN GI /\ x IN U ==> (act:T->V->V) t x IN U`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:T` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    EXPAND_TAC "U" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:F` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "scal" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `sc:F` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul Fq sc a:F` THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e0:V) IN U` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_1 Fq:F` THEN ASM_SIMP_TAC[RING_1; RING_POW_ONE];
    ALL_TAC] THEN
  USE_THEN "irr" (MP_TAC o SPEC `U:V->bool`) THEN
  MLFW_ASM_REWRITE_TAC "irr" [] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th ->
    UNDISCH_TAC `(e0:V) IN U` THEN ASM_REWRITE_TAC[th; IN_SING])
   ASSUME_TAC) THEN
  X_GEN_TAC `a:F` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:F->V->V) a e0 IN U` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:F` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `a:F = b` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC FIELD_MODULE_SMUL_INJ THEN
  MAP_EVERY EXISTS_TAC [`Fq:F ring`; `M:V group`; `s:F->V->V`; `e0:V`] THEN
  ASM_REWRITE_TAC[]);;

let FINITE_FIELD_FROBENIUS_FIXED_CARD_LE = prove
 (`!(Fq:F ring) m.
        field Fq /\ FINITE(ring_carrier Fq) /\ ~(m = 0) /\
        (!a. a IN ring_carrier Fq
             ==> ring_pow Fq a (ring_char Fq EXP m) = a)
        ==> CARD(ring_carrier Fq) <= ring_char Fq EXP m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(Fq:F ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `n = ring_char(Fq:F ring) EXP m` THEN
  SUBGOAL_THEN `2 <= n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    TRANS_TAC LE_TRANS `ring_char(Fq:F ring) EXP 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_1] THEN ASM_SIMP_TAC[PRIME_GE_2];
      REWRITE_TAC[LE_EXP] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(m = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fq:F ring`; `n - 1`] FINITE_FIELD_CARD_ROOTS_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier Fq DELETE (ring_0 Fq:F) SUBSET
    {x | x IN ring_carrier Fq /\ ring_pow Fq x (n - 1) = ring_1 Fq}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_DELETE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:F` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`Fq:F ring`; `x:F`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
                 RING_MUL_RID] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
    SUBGOAL_THEN `SUC(n - 1) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_carrier Fq DELETE (ring_0 Fq:F)`;
    `{x:F | x IN ring_carrier Fq /\ ring_pow Fq x (n - 1) = ring_1 Fq}`]
   CARD_SUBSET) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; CARD_DELETE; RING_0] THEN
  SUBGOAL_THEN `gcd(n - 1,CARD(ring_carrier(Fq:F ring)) - 1) <= n - 1`
  MP_TAC THENL [REWRITE_TAC[GCD_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`gcd(n - 1,CARD(ring_carrier(Fq:F ring)) - 1)`,`d:num`) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two scalars with one quadratic relation. Let (G0,e) be a module over k    *)
(* and W a subgroup of G0 that is a module over a field Fq by s. If two      *)
(* distinct scalars x, y of Fq both satisfy x(x w) + de w = ta (x w) on W,   *)
(* then ta w = (x + y) w on W (FIELD_MODULE_QUADRATIC_PAIR). If x, x^p and   *)
(* x^(p^2) all satisfy it, p the characteristic of Fq, and W is not trivial, *)
(* then x^(p^2) = x (FIELD_MODULE_QUADRATIC_FROBENIUS): either x^p = x, or   *)
(* the pairs (x,x^p) and (x^p,x^(p^2)) give x + x^p = x^p + x^(p^2).         *)
(* ------------------------------------------------------------------------- *)

let FIELD_MODULE_QUADRATIC_PAIR = prove
 (`!(k:K ring) (G0:V group) e (Fq:F ring) W s ta de x y.
        module k (G0,e) /\ ta IN ring_carrier k /\ de IN ring_carrier k /\
        field Fq /\ W subgroup_of G0 /\
        module Fq (subgroup_generated G0 W,s) /\
        x IN ring_carrier Fq /\ y IN ring_carrier Fq /\ ~(x = y) /\
        (!w. w IN W
             ==> group_mul G0 (s x (s x w)) (e de w) = e ta (s x w)) /\
        (!w. w IN W
             ==> group_mul G0 (s y (s y w)) (e de w) = e ta (s y w))
        ==> !w. w IN W ==> e ta w = s (ring_add Fq x y) w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kmod") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fmod")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qx")
        (LABEL_TAC "qy"))))))))))) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G0 W) = (W:V->bool) /\
    (!v. v IN W ==> v IN group_carrier G0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  USE_THEN "fmod" (fun th -> MAP_EVERY (ASSUME_TAC o
     REWRITE_RULE[ASSUME
       `group_carrier(subgroup_generated G0 W) = (W:V->bool)`;
       CONJUNCT2 SUBGROUP_GENERATED; GROUP_DIV_SUBGROUP_GENERATED] o
     C MATCH_MP th)
   [MODULE_SMUL; MODULE_MUL_SMUL; MODULE_SUB_SMUL; MODULE_1_SMUL]) THEN
  USE_THEN "kmod" (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [MODULE_SMUL; MODULE_SMUL_DIV]) THEN
  X_GEN_TAC `w0:V` THEN DISCH_TAC THEN
  ABBREV_TAC `u = ring_sub Fq (x:F) y` THEN
  SUBGOAL_THEN `(u:F) IN ring_carrier Fq /\ ~(u = ring_0 Fq)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `w = (s:F->V->V) (ring_inv Fq u) w0` THEN
  SUBGOAL_THEN `(w:V) IN W` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:F->V->V) u w = w0` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    TRANS_TAC EQ_TRANS
     `(s:F->V->V) (ring_mul Fq u (ring_inv Fq u)) w0` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_RINV]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `w0:V`)) THEN
  SUBGOAL_THEN
   `(s:F->V->V) x w IN W /\ s y w IN W /\
    s x (s x w) IN W /\ s y (s y w) IN W`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:K->V->V) de w IN group_carrier G0 /\
    (s:F->V->V) x w IN group_carrier G0 /\ s y w IN group_carrier G0 /\
    s x (s x w) IN group_carrier G0 /\ s y (s y w) IN group_carrier G0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_div G0 ((s:F->V->V) x (s x w)) (s y (s y w))` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[] THEN
    USE_THEN "qx" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(w:V) IN W`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "qy" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(w:V) IN W`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!(G:V group) a b d.
          a IN group_carrier G /\ b IN group_carrier G /\
          d IN group_carrier G
          ==> group_div G (group_mul G a d) (group_mul G b d) =
              group_div G a b`,
      GROUP_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(s:F->V->V) (ring_sub Fq (ring_mul Fq x x) (ring_mul Fq y y)) w` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(s:F->V->V) (ring_mul Fq (ring_add Fq x y) u) w` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_ADD]] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "u" THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
   (`!r (x:F) y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_add r x y) (ring_sub r x y) =
            ring_sub r (ring_mul r x x) (ring_mul r y y)`,
    RING_TAC))) THEN
  ASM_REWRITE_TAC[]);;

let FIELD_MODULE_QUADRATIC_FROBENIUS = prove
 (`!(k:K ring) (G0:V group) e (Fq:F ring) W s ta de x y z.
        module k (G0,e) /\ ta IN ring_carrier k /\ de IN ring_carrier k /\
        field Fq /\ prime(ring_char Fq) /\ W subgroup_of G0 /\
        module Fq (subgroup_generated G0 W,s) /\ ~(W = {group_id G0}) /\
        x IN ring_carrier Fq /\
        y = ring_pow Fq x (ring_char Fq) /\
        z = ring_pow Fq y (ring_char Fq) /\
        (!w. w IN W
             ==> group_mul G0 (s x (s x w)) (e de w) = e ta (s x w)) /\
        (!w. w IN W
             ==> group_mul G0 (s y (s y w)) (e de w) = e ta (s y w)) /\
        (!w. w IN W
             ==> group_mul G0 (s z (s z w)) (e de w) = e ta (s z w))
        ==> z = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "yeq")
       (CONJUNCTS_THEN2 (LABEL_TAC "zeq") (CONJUNCTS_THEN2 (LABEL_TAC "qx")
        (CONJUNCTS_THEN2 (LABEL_TAC "qy") (LABEL_TAC "qz")))))))))))))) THEN
  SUBGOAL_THEN `(y:F) IN ring_carrier Fq /\ (z:F) IN ring_carrier Fq`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_CASES_TAC `x:F = y` THENL
   [UNDISCH_TAC `x:F = y` THEN USE_THEN "zeq" MP_TAC THEN
    USE_THEN "yeq" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y:F = z)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x:F = y)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPEC `Fq:F ring` RING_MONOMORPHISM_FROBENIUS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    USE_THEN "yeq" (SUBST1_TAC o SYM) THEN
    USE_THEN "zeq" (SUBST1_TAC o SYM) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "yeq" (K ALL_TAC) THEN REMOVE_THEN "zeq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> (e:K->V->V) ta w = (s:F->V->V) (ring_add Fq x y) w`
  (LABEL_TAC "pxy") THENL
   [MATCH_MP_TAC FIELD_MODULE_QUADRATIC_PAIR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `G0:V group`; `de:K`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> (e:K->V->V) ta w = (s:F->V->V) (ring_add Fq y z) w`
  (LABEL_TAC "pyz") THENL
   [MATCH_MP_TAC FIELD_MODULE_QUADRATIC_PAIR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `G0:V group`; `de:K`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?e0:V. e0 IN W /\ ~(e0 = group_id G0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    UNDISCH_TAC `~(W = {group_id (G0:V group)})` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add Fq (x:F) y = ring_add Fq y z` MP_TAC THENL
   [MATCH_MP_TAC FIELD_MODULE_SMUL_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`Fq:F ring`; `subgroup_generated G0 (W:V->bool)`; `s:F->V->V`;
      `e0:V`] THEN
    ASM_SIMP_TAC[RING_ADD; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "pxy" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(e0:V) IN W`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "pyz" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(e0:V) IN W`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x:F) IN ring_carrier Fq`; `(y:F) IN ring_carrier Fq`;
    `(z:F) IN ring_carrier Fq`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REPEAT DISCH_TAC THEN POP_ASSUM MP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(x:F) IN ring_carrier Fq`; `(y:F) IN ring_carrier Fq`;
    `(z:F) IN ring_carrier Fq`] THEN
  SPEC_TAC(`z:F`,`z:F`) THEN SPEC_TAC(`y:F`,`y:F`) THEN
  SPEC_TAC(`x:F`,`x:F`) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra on k^2 = free_module k {i | i < 2}. The trace and the      *)
(* determinant of an endomorphism are in k                                   *)
(* (FREE_MODULE_2_TRACE_DET_IN_CARRIER); an endomorphism f satisfies         *)
(* f(f v) + det(f) v = trace(f) f(v) (FREE_MODULE_2_CAYLEY_HAMILTON_MUL, the *)
(* Cayley-Hamilton identity without a subtraction); the relation             *)
(* f(f v) + de v = ta f(v) passes to a conjugate f' with f' o b = b o f, b   *)
(* onto (FREE_MODULE_2_QUADRATIC_CONJUGATE).                                 *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_TRACE_DET_IN_CARRIER = prove
 (`!(k:K ring) f.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i | i < 2}) f
        ==> module_trace k (free_module k {i:num | i < 2}) f IN
            ring_carrier k /\
            module_det k (free_module k {i:num | i < 2}) f IN
            ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `f:(num->K)->num->K`]
    FREE_MODULE_TRACE_DET_LT_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`k:K ring`; `f:(num->K)->num->K`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL]);;

let FREE_MODULE_2_CAYLEY_HAMILTON_MUL = prove
 (`!(k:K ring) f v.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i | i < 2}) f /\
        v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> group_mul (FST(free_module k {i:num | i < 2})) (f(f v))
              (SND(free_module k {i:num | i < 2})
                 (module_det k (free_module k {i:num | i < 2}) f) v) =
            SND(free_module k {i:num | i < 2})
              (module_trace k (free_module k {i:num | i < 2}) f) (f v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `f:(num->K)->num->K`; `v:num->K`]
    FREE_MODULE_2_CAYLEY_HAMILTON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `f:(num->K)->num->K`]
    FREE_MODULE_2_TRACE_DET_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:(num->K)->num->K) v IN
    group_carrier(FST(free_module k {i:num | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
   (`!(G:V group) a b.
        a IN group_carrier G /\ b IN group_carrier G
        ==> group_mul G (group_div G a b) b = a`,
    GROUP_TAC))) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(ISPEC `k:K ring` FREE_MODULE_2_CLOSED)) THEN
  ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_QUADRATIC_CONJUGATE = prove
 (`!(k:K ring) f f' b ta de.
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i | i < 2}) b /\
        ta IN ring_carrier k /\ de IN ring_carrier k /\
        (!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> f v IN group_carrier(FST(free_module k {i:num | i < 2}))) /\
        (!w. w IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> ?v. v IN group_carrier(FST(free_module k {i:num | i < 2})) /\
                     b v = w) /\
        (!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> f'(b v) = b(f v)) /\
        (!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> group_mul (FST(free_module k {i:num | i < 2})) (f(f v))
                   (SND(free_module k {i:num | i < 2}) de v) =
                 SND(free_module k {i:num | i < 2}) ta (f v))
        ==> !w. w IN group_carrier(FST(free_module k {i:num | i < 2}))
                ==> group_mul (FST(free_module k {i:num | i < 2}))
                      (f'(f' w))
                      (SND(free_module k {i:num | i < 2}) de w) =
                    SND(free_module k {i:num | i < 2}) ta (f' w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fc")
    (CONJUNCTS_THEN2 (LABEL_TAC "onto") (CONJUNCTS_THEN2 (LABEL_TAC "conj")
     (LABEL_TAC "quad"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN])
  THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASSUME_TAC(REWRITE_RULE[MODULE_FREE_MODULE]
   (ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
            `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL)) THEN
  X_GEN_TAC `w:num->K` THEN DISCH_TAC THEN
  USE_THEN "onto" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->K`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN
   `(f:(num->K)->num->K) v IN
    group_carrier(FST(free_module k {i:num | i < 2})) /\
    f (f v) IN group_carrier(FST(free_module k {i:num | i < 2}))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "conj" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "quad" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(v:num->K) IN
             group_carrier(FST(free_module k {i:num | i < 2}))`))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `b:(num->K)->num->K`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The plane k^2 with a line over another field. Let W be a subgroup of k^2  *)
(* that is a module over a field Fe of maps (a line over Fe in the           *)
(* applications), and let operators act on k^2 linearly over k and on W by   *)
(* scalars of Fe.                                                            *)
(*                                                                           *)
(* FREE_MODULE_2_CONJUGATE_SCALARS_FROBENIUS: if with every operator t of    *)
(* scalar sc there is an operator t' with t' b = b t, b linear and onto, of  *)
(* scalar sc^p, p the characteristic of Fe, then sc^(p^2) = sc for every     *)
(* scalar: t, t' and t'' have the same trace and determinant on k^2.         *)
(*                                                                           *)
(* FREE_MODULE_2_TRACE_OF_LINE_SCALAR: if a linear f acts on W by x <> 0     *)
(* with x x^q = N and x + x^q = n for rational integers N and n, and has     *)
(* determinant N, then its trace is n.                                       *)
(*                                                                           *)
(* FREE_MODULE_2_LINE_FIXED_VECTORS: let GH be a set of operators that fix   *)
(* W pointwise and is stable under conjugation by b, b linear and injective, *)
(* in a set GI of operators as in the first statement. If some operator of   *)
(* GI has a scalar sc with sc^p <> sc, then GH fixes k^2 pointwise: if not,  *)
(* the fixed vectors of GH are a line k e0 that b preserves, on which the    *)
(* scalars of t and t' agree.                                                *)
(* ------------------------------------------------------------------------- *)

(* The module laws of a module (subgroup_generated G0 W,(\a x. a x)) on W.   *)

let FIELD_LINE_MODULE_CLAUSES wsub fmod =
  let wcar = MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP wsub in
  map (fun th ->
    REWRITE_RULE[wcar; CONJUNCT2 SUBGROUP_GENERATED;
                 GROUP_POW_SUBGROUP_GENERATED] (MATCH_MP th fmod))
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL; MODULE_1_SMUL;
    MODULE_0_SMUL; MODULE_OF_NUM_SMUL];;

let FIELD_LINE_MODULE_TAC : tactic =
  USE_THEN "wsub" (fun wsub -> USE_THEN "fmod" (fun fmod ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["msmul"; "madd"; "mmul"; "mone"; "mzero"; "mnum"]
          (FIELD_LINE_MODULE_CLAUSES wsub fmod))));;

let FREE_MODULE_2_CONJUGATE_SCALARS_FROBENIUS = prove
 (`!(k:K ring) (Fe:((num->K)->num->K)ring) W (GI:T->bool) act b.
        field k /\ field Fe /\ prime(ring_char Fe) /\
        W subgroup_of FST(free_module k {i:num | i < 2}) /\
        ~(W = {group_id(FST(free_module k {i:num | i < 2}))}) /\
        module Fe
         (subgroup_generated (FST(free_module k {i:num | i < 2})) W,
          (\a x. a x)) /\
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i | i < 2}) b /\
        (!w. w IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> ?v. v IN group_carrier(FST(free_module k {i:num | i < 2})) /\
                     b v = w) /\
        (!t. t IN GI
             ==> module_homomorphism k
                  (free_module k {i:num | i < 2},free_module k {i | i < 2})
                  (act t)) /\
        (!t sc. t IN GI /\ sc IN ring_carrier Fe /\
                (!x. x IN W ==> act t x = sc x)
                ==> ?t'. t' IN GI /\
                         (!v. v IN group_carrier
                                    (FST(free_module k {i:num | i < 2}))
                              ==> act t' (b v) = b (act t v)) /\
                         (!x. x IN W
                              ==> act t' x =
                                  ring_pow Fe sc (ring_char Fe) x))
        ==> !t sc. t IN GI /\ sc IN ring_carrier Fe /\
                   (!x. x IN W ==> act t x = sc x)
                   ==> ring_pow Fe sc (ring_char Fe EXP 2) = sc`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wsub")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fmod")
     (CONJUNCTS_THEN2 (LABEL_TAC "bhom") (CONJUNCTS_THEN2 (LABEL_TAC "onto")
      (CONJUNCTS_THEN2 (LABEL_TAC "ahom") (LABEL_TAC "conj")))))))))) THEN
  FIELD_LINE_MODULE_TAC THEN
  SUBGOAL_THEN
   `!x. x IN W
        ==> x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  (LABEL_TAC "WV") THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k:K = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t v. (t:T) IN GI /\
          v IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
          ==> (act:T->(num->K)->num->K) t v IN
              group_carrier(FST(free_module k {i:num | i < 2}))`
  (LABEL_TAC "amem") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ahom" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(t:T) IN GI`))) THEN
    DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t sc ta de.
        (t:T) IN GI /\ sc IN ring_carrier Fe /\
        (!x. x IN W ==> (act:T->(num->K)->num->K) t x = sc x) /\
        (!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> group_mul (FST(free_module k {i:num | i < 2}))
                   (act t (act t v))
                   (SND(free_module k {i:num | i < 2}) de v) =
                 SND(free_module k {i:num | i < 2}) ta (act t v))
        ==> !w. w IN W
                ==> group_mul (FST(free_module k {i:num | i < 2}))
                      (sc (sc w))
                      (SND(free_module k {i:num | i < 2}) de w) =
                    SND(free_module (k:K ring) {i:num | i < 2}) ta (sc w)`
  (LABEL_TAC "quadW") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(sc:(num->K)->num->K) w IN W` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:num->K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun u -> u = `de:K`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:T`; `sc:(num->K)->num->K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism k
     (free_module k {i:num | i < 2},free_module k {i | i < 2})
     ((act:T->(num->K)->num->K) t)`
  ASSUME_TAC THENL
   [USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ta = module_trace k (free_module (k:K ring) {i:num | i < 2})
           ((act:T->(num->K)->num->K) t)` THEN
  ABBREV_TAC
   `de = module_det k (free_module (k:K ring) {i:num | i < 2})
           ((act:T->(num->K)->num->K) t)` THEN
  SUBGOAL_THEN `(ta:K) IN ring_carrier k /\ (de:K) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ta"; "de"] THEN
    MATCH_MP_TAC FREE_MODULE_2_TRACE_DET_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> group_mul (FST(free_module k {i:num | i < 2}))
              ((act:T->(num->K)->num->K) t (act t v))
              (SND(free_module k {i:num | i < 2}) de v) =
            SND(free_module (k:K ring) {i:num | i < 2}) ta (act t v)`
  (LABEL_TAC "q0") THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["ta"; "de"] THEN
    MATCH_MP_TAC FREE_MODULE_2_CAYLEY_HAMILTON_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "conj" (MP_TAC o SPECL [`t:T`; `sc:(num->K)->num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:T` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "s1")))) THEN
  ABBREV_TAC `sc1 = ring_pow Fe (sc:(num->K)->num->K) (ring_char Fe)` THEN
  SUBGOAL_THEN `(sc1:(num->K)->num->K) IN ring_carrier Fe` ASSUME_TAC THENL
   [EXPAND_TAC "sc1" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  USE_THEN "conj" (MP_TAC o SPECL [`t1:T`; `sc1:(num->K)->num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:T` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r2") (LABEL_TAC "s2")))) THEN
  ABBREV_TAC `sc2 = ring_pow Fe (sc1:(num->K)->num->K) (ring_char Fe)` THEN
  SUBGOAL_THEN `(sc2:(num->K)->num->K) IN ring_carrier Fe` ASSUME_TAC THENL
   [EXPAND_TAC "sc2" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> group_mul (FST(free_module k {i:num | i < 2}))
              ((act:T->(num->K)->num->K) t1 (act t1 v))
              (SND(free_module k {i:num | i < 2}) de v) =
            SND(free_module (k:K ring) {i:num | i < 2}) ta (act t1 v)`
  (LABEL_TAC "q1") THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `(act:T->(num->K)->num->K) t`;
      `(act:T->(num->K)->num->K) t1`; `b:(num->K)->num->K`; `ta:K`; `de:K`]
     FREE_MODULE_2_QUADRATIC_CONJUGATE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> group_mul (FST(free_module k {i:num | i < 2}))
              ((act:T->(num->K)->num->K) t2 (act t2 v))
              (SND(free_module k {i:num | i < 2}) de v) =
            SND(free_module (k:K ring) {i:num | i < 2}) ta (act t2 v)`
  (LABEL_TAC "q2") THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `(act:T->(num->K)->num->K) t1`;
      `(act:T->(num->K)->num->K) t2`; `b:(num->K)->num->K`; `ta:K`; `de:K`]
     FREE_MODULE_2_QUADRATIC_CONJUGATE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "quadW" (MP_TAC o SPECL
   [`t:T`; `sc:(num->K)->num->K`; `ta:K`; `de:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "quadW" (MP_TAC o SPECL
   [`t1:T`; `sc1:(num->K)->num->K`; `ta:K`; `de:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "quadW" (MP_TAC o SPECL
   [`t2:T`; `sc2:(num->K)->num->K`; `ta:K`; `de:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
    `SND(free_module (k:K ring) {i:num | i < 2})`;
    `Fe:((num->K)->num->K)ring`; `W:(num->K)->bool`;
    `\(a:(num->K)->num->K) (x:num->K). a x`;
    `ta:K`; `de:K`; `sc:(num->K)->num->K`; `sc1:(num->K)->num->K`;
    `sc2:(num->K)->num->K`]
   FIELD_MODULE_QUADRATIC_FROBENIUS) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MP_TAC(ISPECL
   [`Fe:((num->K)->num->K)ring`; `sc:(num->K)->num->K`;
    `ring_char(Fe:((num->K)->num->K)ring)`;
    `ring_char(Fe:((num->K)->num->K)ring)`] RING_POW_POW) THEN
  ASM_REWRITE_TAC[EXP_2] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let FREE_MODULE_2_TRACE_OF_LINE_SCALAR = prove
 (`!(k:K ring) (Fe:((num->K)->num->K)ring) W f x q n N.
        field k /\ field Fe /\
        W subgroup_of FST(free_module k {i:num | i < 2}) /\
        ~(W = {group_id(FST(free_module k {i:num | i < 2}))}) /\
        module Fe
         (subgroup_generated (FST(free_module k {i:num | i < 2})) W,
          (\a x. a x)) /\
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i | i < 2}) f /\
        x IN ring_carrier Fe /\ ~(x = ring_0 Fe) /\
        (!w. w IN W ==> f w = x w) /\
        module_det k (free_module k {i:num | i < 2}) f = ring_of_num k N /\
        ring_mul Fe x (ring_pow Fe x q) = ring_of_num Fe N /\
        ring_add Fe x (ring_pow Fe x q) = ring_of_num Fe n
        ==> module_trace k (free_module k {i:num | i < 2}) f =
            ring_of_num k n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wsub") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fmod") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "fx") (CONJUNCTS_THEN2 (LABEL_TAC "det")
       (CONJUNCTS_THEN2 (LABEL_TAC "nrm") (LABEL_TAC "trc")))))))))))) THEN
  FIELD_LINE_MODULE_TAC THEN
  SUBGOAL_THEN
   `!x. x IN W
        ==> x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  (LABEL_TAC "WV") THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k:K = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  LABEL_TAC "knum" (REWRITE_RULE[MODULE_FREE_MODULE]
   (ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
            `SND(free_module (k:K ring) {i:num | i < 2})`]
      MODULE_OF_NUM_SMUL)) THEN
  SUBGOAL_THEN
   `?e0:num->K.
        e0 IN W /\ ~(e0 = group_id(FST(free_module k {i:num | i < 2})))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    UNDISCH_TAC
     `~(W = {group_id(FST(free_module (k:K ring) {i:num | i < 2}))})` THEN
    SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w1 = (x:(num->K)->num->K) e0` THEN
  SUBGOAL_THEN `(w1:num->K) IN W` ASSUME_TAC THENL
   [EXPAND_TAC "w1" THEN USE_THEN "msmul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e0:num->K) IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
    (w1:num->K) IN group_carrier(FST(free_module k {i:num | i < 2}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "WV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(w1 = group_id(FST(free_module (k:K ring) {i:num | i < 2})))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(x = ring_0 (Fe:((num->K)->num->K)ring))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`Fe:((num->K)->num->K)ring`;
      `subgroup_generated (FST(free_module (k:K ring) {i:num | i < 2}))
                          (W:(num->K)->bool)`;
      `\(a:(num->K)->num->K) (x:num->K). a x`;
      `x:(num->K)->num->K`; `ring_0 Fe:(num->K)->num->K`; `e0:num->K`]
     FIELD_MODULE_SMUL_INJ) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "wsub" (fun th ->
      ASM_SIMP_TAC[RING_0; MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th;
                   CONJUNCT2 SUBGROUP_GENERATED]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace k (free_module k {i:num | i < 2})
      (f:(num->K)->num->K) IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `f:(num->K)->num->K`]
      FREE_MODULE_2_TRACE_DET_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `f:(num->K)->num->K`; `e0:num->K`]
    FREE_MODULE_2_CAYLEY_HAMILTON_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(num->K)->num->K) e0 = w1 /\ f w1 = (x:(num->K)->num->K) w1`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "w1" THEN CONJ_TAC THEN USE_THEN "fx" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "det" SUBST1_TAC THEN
  SUBGOAL_THEN
   `SND(free_module (k:K ring) {i:num | i < 2}) (ring_of_num k N) e0 =
    ring_pow Fe (x:(num->K)->num->K) q w1`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_of_num (Fe:((num->K)->num->K)ring) N (e0:num->K)` THEN
    CONJ_TAC THENL
     [USE_THEN "knum" (fun th -> ASM_SIMP_TAC[th]) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "mnum" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "nrm" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_mul Fe (x:(num->K)->num->K) (ring_pow Fe x q) =
        ring_mul Fe (ring_pow Fe x q) x`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      EXPAND_TAC "w1" THEN USE_THEN "mmul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(free_module (k:K ring) {i:num | i < 2}))
      ((x:(num->K)->num->K) w1) (ring_pow Fe x q w1) =
    SND(free_module k {i:num | i < 2}) (ring_of_num k n) w1`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_of_num (Fe:((num->K)->num->K)ring) n (w1:num->K)` THEN
    CONJ_TAC THENL
     [USE_THEN "trc" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      USE_THEN "madd" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW];
      USE_THEN "knum" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "mnum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
    `SND(free_module (k:K ring) {i:num | i < 2})`;
    `module_trace k (free_module k {i:num | i < 2}) (f:(num->K)->num->K)`;
    `ring_of_num k n:K`; `w1:num->K`] FIELD_MODULE_SMUL_INJ) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let FREE_MODULE_2_LINE_FIXED_VECTORS = prove
 (`!(k:K ring) (Fe:((num->K)->num->K)ring) W (GI:T->bool) GH act b t0.
        field k /\ field Fe /\
        W subgroup_of FST(free_module k {i:num | i < 2}) /\
        ~(W = {group_id(FST(free_module k {i:num | i < 2}))}) /\
        module Fe
         (subgroup_generated (FST(free_module k {i:num | i < 2})) W,
          (\a x. a x)) /\
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i | i < 2}) b /\
        (!v. v IN group_carrier(FST(free_module k {i:num | i < 2})) /\
             b v = group_id(FST(free_module k {i:num | i < 2}))
             ==> v = group_id(FST(free_module k {i:num | i < 2}))) /\
        (!t. t IN GI
             ==> module_homomorphism k
                  (free_module k {i:num | i < 2},free_module k {i | i < 2})
                  (act t)) /\
        (!t. t IN GH ==> t IN GI) /\
        (!t x. t IN GH /\ x IN W ==> act t x = x) /\
        (!t. t IN GH
             ==> ?t'. t' IN GH /\
                      !v. v IN group_carrier
                                (FST(free_module k {i:num | i < 2}))
                          ==> act t (b v) = b (act t' v)) /\
        (!t. t IN GI
             ==> ?sc. sc IN ring_carrier Fe /\
                      !x. x IN W ==> act t x = sc x) /\
        (!t sc. t IN GI /\ sc IN ring_carrier Fe /\
                (!x. x IN W ==> act t x = sc x)
                ==> ?t'. t' IN GI /\
                         (!v. v IN group_carrier
                                    (FST(free_module k {i:num | i < 2}))
                              ==> act t' (b v) = b (act t v)) /\
                         (!x. x IN W
                              ==> act t' x =
                                  ring_pow Fe sc (ring_char Fe) x)) /\
        t0 IN GI /\
        (!sc. sc IN ring_carrier Fe /\ (!x. x IN W ==> act t0 x = sc x)
              ==> ~(ring_pow Fe sc (ring_char Fe) = sc))
        ==> !t x. t IN GH /\
                  x IN group_carrier(FST(free_module k {i:num | i < 2}))
                  ==> act t x = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wsub") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fmod") (CONJUNCTS_THEN2 (LABEL_TAC "bhom")
     (CONJUNCTS_THEN2 (LABEL_TAC "binj") (CONJUNCTS_THEN2 (LABEL_TAC "ahom")
      (CONJUNCTS_THEN2 (LABEL_TAC "HI") (CONJUNCTS_THEN2 (LABEL_TAC "Hfix")
       (CONJUNCTS_THEN2 (LABEL_TAC "Hconj") (CONJUNCTS_THEN2 (LABEL_TAC "scal")
        (CONJUNCTS_THEN2 (LABEL_TAC "conj") (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "t0"))))))))))))))) THEN
  FIELD_LINE_MODULE_TAC THEN
  SUBGOAL_THEN
   `!x. x IN W
        ==> x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  (LABEL_TAC "WV") THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MAP_EVERY (fun (l,th) ->
    LABEL_TAC l (REWRITE_RULE[MODULE_FREE_MODULE]
     (ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
              `SND(free_module (k:K ring) {i:num | i < 2})`] th)))
   ["ksmul",MODULE_SMUL; "kmul",MODULE_MUL_SMUL; "kone",MODULE_1_SMUL;
    "kzero",MODULE_0_SMUL] THEN
  USE_THEN "bhom" (fun th ->
    let l = CONJUNCTS(REWRITE_RULE
     [MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
      FORALL_IN_IMAGE] th) in
    LABEL_TAC "bmem" (el 0 l) THEN LABEL_TAC "blin" (el 4 l)) THEN
  USE_THEN "ahom" (LABEL_TAC "ah" o REWRITE_RULE
   [MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
    FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `?e0:num->K.
        e0 IN W /\ ~(e0 = group_id(FST(free_module k {i:num | i < 2})))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    UNDISCH_TAC
     `~(W = {group_id(FST(free_module (k:K ring) {i:num | i < 2}))})` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e0:num->K) IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  ASSUME_TAC THENL
   [USE_THEN "WV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  PURE_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:T` (X_CHOOSE_THEN `x1:num->K`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (!t. (t:T) IN GH ==> (act:T->(num->K)->num->K) t y = y)
        ==> ?a. a IN ring_carrier k /\
                y = SND(free_module (k:K ring) {i:num | i < 2}) a e0`
  (LABEL_TAC "lineA") THENL
   [X_GEN_TAC `y:num->K` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `e0:num->K`; `y:num->K`; `x1:num->K`]
      FREE_MODULE_2_INDEPENDENT_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` (X_CHOOSE_THEN `a1:K`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST_ALL_TAC)))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_eq(rand(concl th)) &&
      can (find_term (fun u -> u = `t1:T`)) (concl th))) THEN
    REWRITE_TAC[] THEN
    USE_THEN "HI" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(t1:T) IN GH`))) THEN
    USE_THEN "ah" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t1:T) IN GI`))) THEN
    USE_THEN "ksmul" (fun th -> ASSUME_TAC th) THEN
    USE_THEN "Hfix" (fun th -> ASSUME_TAC th) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0. c0 IN ring_carrier k /\
         (b:(num->K)->num->K) e0 =
         SND(free_module (k:K ring) {i:num | i < 2}) c0 e0`
  (X_CHOOSE_THEN `c0:K` STRIP_ASSUME_TAC) THENL
   [USE_THEN "lineA" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "bmem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:T` THEN DISCH_TAC THEN
    USE_THEN "Hconj" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(t:T) IN GH`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `t':T`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e0:num->K`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    USE_THEN "Hfix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c0:K = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(e0 = group_id(FST(free_module (k:K ring) {i:num | i < 2})))` THEN
    REWRITE_TAC[] THEN USE_THEN "binj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "kzero" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "scal" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(t0:T) IN GI`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `sc0:(num->K)->num->K`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0"))) THEN
  USE_THEN "conj" (MP_TAC o SPECL [`t0:T`; `sc0:(num->K)->num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0':T` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "s0'")))) THEN
  USE_THEN "t0" (MP_TAC o SPEC `sc0:(num->K)->num->K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC `sc1 = ring_pow Fe (sc0:(num->K)->num->K) (ring_char Fe)` THEN
  SUBGOAL_THEN `(sc1:(num->K)->num->K) IN ring_carrier Fe` ASSUME_TAC THENL
   [EXPAND_TAC "sc1" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sc0:(num->K)->num->K) e0 IN W /\ (sc1:(num->K)->num->K) e0 IN W`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "msmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sc0:(num->K)->num->K) e0 IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
    (sc1:(num->K)->num->K) e0 IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "WV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Fe:((num->K)->num->K)ring`;
    `subgroup_generated (FST(free_module (k:K ring) {i:num | i < 2}))
                        (W:(num->K)->bool)`;
    `\(a:(num->K)->num->K) (x:num->K). a x`;
    `sc1:(num->K)->num->K`; `sc0:(num->K)->num->K`; `e0:num->K`]
   FIELD_MODULE_SMUL_INJ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "wsub" (fun th ->
    ASM_REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th;
                    CONJUNCT2 SUBGROUP_GENERATED]) THEN
  SUBGOAL_THEN
   `?la. la IN ring_carrier k /\
         (sc0:(num->K)->num->K) e0 =
         SND(free_module (k:K ring) {i:num | i < 2}) la e0`
  (X_CHOOSE_THEN `la:K` STRIP_ASSUME_TAC) THENL
   [USE_THEN "lineA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "Hfix" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:T->(num->K)->num->K) t0' ((b:(num->K)->num->K) e0) =
    SND(free_module (k:K ring) {i:num | i < 2}) c0
      ((sc1:(num->K)->num->K) e0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `(b:(num->K)->num->K) e0`)) THEN
    TRANS_TAC EQ_TRANS
     `SND(free_module (k:K ring) {i:num | i < 2}) c0
        ((act:T->(num->K)->num->K) t0' e0)` THEN
    CONJ_TAC THENL
     [USE_THEN "ah" (fun th ->
        MATCH_MP_TAC(el 4 (CONJUNCTS
          (MATCH_MP th (ASSUME `(t0':T) IN GI`))))) THEN
      ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN USE_THEN "s0'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:(num->K)->num->K) ((act:T->(num->K)->num->K) t0 e0) =
    SND(free_module (k:K ring) {i:num | i < 2}) c0
      ((sc0:(num->K)->num->K) e0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(act:T->(num->K)->num->K) t0 e0 = (sc0:(num->K)->num->K) e0`
    SUBST1_TAC THENL
     [USE_THEN "s0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `(sc0:(num->K)->num->K) e0`)) THEN
    TRANS_TAC EQ_TRANS
     `SND(free_module (k:K ring) {i:num | i < 2}) la
        ((b:(num->K)->num->K) e0)` THEN
    CONJ_TAC THENL
     [USE_THEN "blin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `(b:(num->K)->num->K) e0`)) THEN
    TRANS_TAC EQ_TRANS
     `SND(free_module (k:K ring) {i:num | i < 2}) (ring_mul k la c0)
        (e0:num->K)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "kmul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ring_mul k (la:K) c0 = ring_mul k c0 la`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "kmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(free_module (k:K ring) {i:num | i < 2}) c0
      ((sc1:(num->K)->num->K) e0) =
    SND(free_module (k:K ring) {i:num | i < 2}) c0
      ((sc0:(num->K)->num->K) e0)`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun u -> u = `c0:K`)) (rand(concl th)) &&
      can (find_term (fun u -> u = `b:(num->K)->num->K`))
          (lhand(concl th)) &&
      can (find_term (fun u -> u = `act:T->(num->K)->num->K`))
          (lhand(concl th))))) THEN
    USE_THEN "rel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> SND(free_module (k:K ring) {i:num | i < 2}) (ring_inv k c0)
              (SND(free_module k {i:num | i < 2}) c0 u) = u`
  (LABEL_TAC "canc") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `SND(free_module (k:K ring) {i:num | i < 2})
        (ring_mul k (ring_inv k c0) c0) (u:num->K)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "kmul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_LINV] THEN USE_THEN "kone" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "canc" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME
     `(sc1:(num->K)->num->K) e0 IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`)) THEN
    MP_TAC(MATCH_MP th (ASSUME
     `(sc0:(num->K)->num->K) e0 IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun u -> u = `sc1:(num->K)->num->K`))
        (lhand(concl th)) &&
    can (find_term (fun u -> u = `c0:K`)) (lhand(concl th)))) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Conjugates in a Galois group acting on a set: for s and t in the group    *)
(* the conjugate t' = s o t o s^-1 is in the group, t'(s y) = s(t y), and    *)
(* t' (s v) = s (t v) for the action (GALOIS_GROUP_CONJUGATE_ACTION). A ring *)
(* monomorphism reflects n-th powers that it sends to J-th powers of u and   *)
(* of u^n (RING_MONOMORPHISM_POW_POW_EQ).                                    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_CONJUGATE_ACTION = prove
 (`!(k:A ring) (l:B ring) h (X:V->bool) act s t.
        group_action (galois_group(k,l) h) X act /\
        s IN group_carrier(galois_group(k,l) h) /\
        t IN group_carrier(galois_group(k,l) h)
        ==> s o t o inverse s IN group_carrier(galois_group(k,l) h) /\
            (!y. (s o t o inverse s) (s y) = s(t y)) /\
            (!v. v IN X
                 ==> act (s o t o inverse s) (act s v) = act s (act t v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:B->B) o (t:B->B) o inverse s IN
    group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. inverse (s:B->B) (s y) = y` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      rand(rator(concl th)) = `s:B->B`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(LABEL_TAC "mul" o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `v:V` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `(act:(B->B)->V->V) (((s:B->B) o (t:B->B) o inverse s) o s) v` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "mul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((s:B->B) o (t:B->B) o inverse s) o s = s o t`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MONOMORPHISM_POW_POW_EQ = prove
 (`!(r:A ring) (r':B ring) io x y u J n.
        ring_monomorphism(r,r') io /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        u IN ring_carrier r' /\
        io x = ring_pow r' u J /\
        io y = ring_pow r' (ring_pow r' u n) J
        ==> y = ring_pow r x n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC MULT_SYM);;

(* An element and its inverse act as inverse maps.                           *)

let GALOIS_GROUP_ACTION_INVERSE = prove
 (`!(k:A ring) (l:B ring) h (X:V->bool) act s v.
        group_action (galois_group(k,l) h) X act /\
        s IN group_carrier(galois_group(k,l) h) /\ v IN X
        ==> act (inverse s) (act s v) = v /\ act s (act (inverse s) v) = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_INVERSE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
    rand(rator(concl th)) = `s:B->B`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
   (CONJUNCTS_THEN2 (LABEL_TAC "id") (LABEL_TAC "mul"))) THEN
  SUBGOAL_THEN `inverse (s:B->B) o s = I /\ s o inverse s = I`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `(act:(B->B)->V->V) (inverse (s:B->B) o s) v`;
    TRANS_TAC EQ_TRANS `(act:(B->B)->V->V) ((s:B->B) o inverse s) v`] THEN
  (CONJ_TAC THENL
    [CONV_TAC SYM_CONV THEN USE_THEN "mul" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[];
     ASM_REWRITE_TAC[] THEN USE_THEN "id" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[]]));;

(* Norm and trace under the Frobenius map through an embedding. Let io embed *)
(* r in a domain r' and io x = u^j with j = 1 or j = p, where u <> 0 and     *)
(* u^(p^2) = u. If u^(p + 1) = N and u + u^p = n for rational integers N and *)
(* n, then x <> 0, x x^p = N and x + x^p = n.                                *)

let RING_MONOMORPHISM_FROBENIUS_NORM_TRACE = prove
 (`!(r:A ring) (r':B ring) io x u p j n N.
        ring_monomorphism (r,r') io /\ integral_domain r' /\
        x IN ring_carrier r /\ u IN ring_carrier r' /\ ~(u = ring_0 r') /\
        (j = 1 \/ j = p) /\ io x = ring_pow r' u j /\
        ring_pow r' u (p EXP 2) = u /\
        ring_pow r' u (p + 1) = ring_of_num r' N /\
        ring_add r' u (ring_pow r' u p) = ring_of_num r' n
        ==> ~(x = ring_0 r) /\
            ring_mul r x (ring_pow r x p) = ring_of_num r N /\
            ring_add r x (ring_pow r x p) = ring_of_num r n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "jc")
     (CONJUNCTS_THEN2 (LABEL_TAC "iox") (CONJUNCTS_THEN2 (LABEL_TAC "u2")
      (CONJUNCTS_THEN2 (LABEL_TAC "nrm") (LABEL_TAC "trc")))))))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  ABBREV_TAC `y = (io:A->B) x` THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier r'` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r' (u:B) p IN ring_carrier r' /\
    ring_mul r' (ring_pow r' u p) u = ring_of_num r' N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN USE_THEN "nrm" (SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(u:B) IN ring_carrier r'` THEN
    SIMP_TAC[RING_POW_ADD; RING_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r' (y:B) (ring_pow r' y p) = ring_of_num r' N /\
    ring_add r' y (ring_pow r' y p) = ring_of_num r' n /\
    ~(y = ring_0 r')`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "iox" MP_TAC THEN
    USE_THEN "jc" (DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `ring_mul r' (ring_pow r' (u:B) p) u` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `ring_pow r' (ring_pow r' (u:B) p) p = u`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW; GSYM EXP_2]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0] THEN
      TRANS_TAC EQ_TRANS `ring_add r' (u:B) (ring_pow r' u p)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REMOVE_THEN "iox" (K ALL_TAC) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(y:B = ring_0 r')` THEN
    REWRITE_TAC[] THEN EXPAND_TAC "y" THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    USE_THEN "inj" MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                   RING_POW; RING_MUL; RING_OF_NUM]);
    USE_THEN "inj" MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                   RING_POW; RING_ADD; RING_OF_NUM])]);;

(* ========================================================================= *)
(* The p-adic side.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Frobenius element of Gal(c/Q_p): it raises the roots of unity of order  *)
(* prime to p to the p-th power.                                             *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_FROBENIUS_ELEMENT = prove
 (`!p (c:C ring) h.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h
        ==> ?fb. fb IN group_carrier(galois_group(padic_number_field p,c) h) /\
                 !z n. z IN ring_carrier c /\ ~(p divides n) /\
                       ring_pow c z n = ring_1 c
                       ==> fb z = ring_pow c z p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    finite_extension(padic_number_field p,padic_number_field p) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[algebraic_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_MESON_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `M0:((num->int->bool)#(num->int->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `M0:((num->int->bool)#(num->int->bool)->bool)->bool`]
   PADIC_GALOIS_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tame character under conjugation by a Frobenius element, and its      *)
(* power that is the cyclotomic character. Let fb act on the roots of unity  *)
(* of order prime to p as the p-th power. If t is in the inertia group and   *)
(* t' fb = fb t, then t' is in the inertia group and, for z^n = p with n     *)
(* prime to p, the tame character of z at t' is the p-th power of that at t  *)
(* (PADIC_TAME_CHARACTER_FROBENIUS_CONJUGATE): t z / z is an n-th root of    *)
(* unity and t' z / z = fb(t z / z). For z^(p^f - 1) = p the power           *)
(* (p^f - 1) / (p - 1) of the tame character of z at an inertia element sg   *)
(* is the residue of the cyclotomic character of sg                          *)
(* (PADIC_TAME_CHARACTER_POW_CYCLOTOMIC_CHARACTER).                          *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_CHARACTER_FROBENIUS_CONJUGATE = prove
 (`!p (c:C ring) h av fb t t' z n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        fb IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
        (!y m. y IN ring_carrier c /\ ~(p divides m) /\
               ring_pow c y m = ring_1 c
               ==> fb y = ring_pow c y p) /\
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ av y <= &1
             ==> av(ring_sub c (t y) y) < &1) /\
        t' IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
        (!x. x IN ring_carrier c ==> t'(fb x) = fb(t x)) /\
        z IN ring_carrier c /\ ~(p divides n) /\
        ring_pow c z n = ring_of_num c p
        ==> (!y. y IN ring_carrier c /\ av y <= &1
                 ==> av(ring_sub c (t' y) y) < &1) /\
            tame_character
             (c,{x | x IN ring_carrier c /\ av x <= &1},
                {x | x IN ring_carrier c /\ av x < &1}) z t' =
            ring_pow
             (quotient_ring
               (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
               {x | x IN ring_carrier c /\ av x < &1})
             (tame_character
               (c,{x | x IN ring_carrier c /\ av x <= &1},
                  {x | x IN ring_carrier c /\ av x < &1}) z t) p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    MP_TAC(MATCH_MP PADIC_INERTIA_TAME_RATIO_CONJUGATE
      (end_itlist CONJ (hp @ [el 0 rest] @ snd(chop_list 2 rest)))) THEN
    LABEL_TAC "ratio"
     (REWRITE_RULE hp
       (ISPECL [`p:num`; `c:C ring`;
                `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                `av:C->real`] PADIC_INERTIA_TAME_RATIO)) THEN
    LABEL_TAC "frob" (el 1 rest) THEN
    MAP_EVERY ASSUME_TAC
     (el 0 hp :: el 0 rest :: snd(chop_list 2 rest))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(p divides 0)` THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (z:C) n = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ratio" (MP_TAC o SPECL [`t:C->C`; `z:C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC (MP_TAC o SPEC `n:num`)))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism(c,c) (t:C->C)`)];
    DISCH_TAC] THEN
  USE_THEN "ratio" (MP_TAC o SPECL [`t':C->C`; `z:C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = `ring_div c ((t':C->C) z) z`)) THEN
  SUBGOAL_THEN
   `(fb:C->C)(ring_div c ((t:C->C) z) z) =
    ring_pow c (ring_div c (t z) z) p`
  SUBST1_TAC THENL
   [USE_THEN "frob" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`]
    MLFW_COSET_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS th))) THEN
  PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL]);;

let PADIC_TAME_CHARACTER_POW_CYCLOTOMIC_CHARACTER = prove
 (`!p (c:C ring) h av f z sg.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        1 <= f /\ z IN ring_carrier c /\
        ring_pow c z (p EXP f - 1) = ring_of_num c p /\
        sg IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ av y <= &1
             ==> av(ring_sub c (sg y) y) < &1)
        ==> ?N. cyclotomic_character c p sg = &N /\
                ring_pow
                 (quotient_ring
                   (subring_generated c
                     {x | x IN ring_carrier c /\ av x <= &1})
                   {x | x IN ring_carrier c /\ av x < &1})
                 (tame_character
                   (c,{x | x IN ring_carrier c /\ av x <= &1},
                      {x | x IN ring_carrier c /\ av x < &1}) z sg)
                 ((p EXP f - 1) DIV (p - 1)) =
                ring_of_num
                 (quotient_ring
                   (subring_generated c
                     {x | x IN ring_carrier c /\ av x <= &1})
                   {x | x IN ring_carrier c /\ av x < &1}) N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    LABEL_TAC "cyc"
     (REWRITE_RULE (hp @ rest)
       (ISPECL [`p:num`; `c:C ring`;
                `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                `av:C->real`; `f:num`; `z:C`; `sg:C->C`]
          PADIC_TAME_CHARACTER_POW_CYCLOTOMIC)) THEN
    MAP_EVERY ASSUME_TAC (el 0 hp :: el 1 hp :: rest)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zr:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `zr:C`; `sg:C->C`]
    CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
    MATCH_MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`] GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM; PRIME_IMP_NZ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[NUM_OF_INT] THEN
  DISCH_TAC THEN
  EXISTS_TAC `num_of_int(cyclotomic_character c p (sg:C->C))` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "cyc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Residues in the unit ball. A rational integer n with |n - y| < 1 for y in *)
(* the unit ball has the residue of y (PADIC_UNIT_BALL_COSET_OF_NUM). If sg  *)
(* z = a z for an element sg of the Galois group and z^n = p, then a has     *)
(* absolute value 1, its residue is the tame character of z at sg, and a^n = *)
(* 1 (PADIC_TAME_CHARACTER_SCALAR).                                          *)

let PADIC_UNIT_BALL_COSET_OF_NUM = prove
 (`!p (c:C ring) h av n y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        y IN ring_carrier c /\ av y <= &1 /\
        av(ring_sub c (ring_of_num c n) y) < &1
        ==> ring_of_num
             (quotient_ring
               (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
               {x | x IN ring_carrier c /\ av x < &1}) n =
            ring_coset
             (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
             {x | x IN ring_carrier c /\ av x < &1} y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    MAP_EVERY ASSUME_TAC rest) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `(y:C) IN v /\ ring_of_num c n IN (v:C->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `n:num`]
        RING_OF_NUM) THEN
      ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`;
                 `ring_of_num c n:C`; `y:C`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  PADIC_BALL_UNFOLD_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]);;

let PADIC_TAME_CHARACTER_SCALAR = prove
 (`!p (c:C ring) h av sg z a n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        sg IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
        z IN ring_carrier c /\ a IN ring_carrier c /\ ~(n = 0) /\
        ring_pow c z n = ring_of_num c p /\ sg z = ring_mul c a z
        ==> av a = &1 /\
            tame_character
             (c,{x | x IN ring_carrier c /\ av x <= &1},
                {x | x IN ring_carrier c /\ av x < &1}) z sg =
            ring_coset
             (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
             {x | x IN ring_carrier c /\ av x < &1} a /\
            ring_pow c a n = ring_1 c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    LABEL_TAC "ratio"
     (REWRITE_RULE hp
       (ISPECL [`p:num`; `c:C ring`;
                `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                `av:C->real`; `sg:C->C`; `z:C`] PADIC_INERTIA_TAME_RATIO)) THEN
    MAP_EVERY ASSUME_TAC rest) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(z:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (z:C) n = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (sg:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ratio" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_div c (ring_mul c a z) z = (a:C)` SUBST1_TAC THENL
   [MATCH_MP_TAC MLFW_FIELD_MUL_DIV_CANCEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    (ASSUME `ring_homomorphism(c,c) (sg:C->C)`)]);;

(* ------------------------------------------------------------------------- *)
(* The two lemmas against the constant digit patterns. Let s be a finite     *)
(* flat cocommutative Hopf algebra over Z_p with local Cartier dual whose    *)
(* points are a Galois module M killed by p. Then no x <> 1 of M has every   *)
(* inertia element t acting on it as x |-> x^n, n the exponent of t on the   *)
(* p-th roots of unity (HOPF_MODEL_LOCAL_DUAL_NO_CYCLOTOMIC_ELEMENT:         *)
(* flatext.ml's HOPF_POINTS_PADIC_LOCAL_DUAL_NO_CYCLOTOMIC carried to M).    *)
(* ------------------------------------------------------------------------- *)

let HOPF_MODEL_LOCAL_DUAL_NO_CYCLOTOMIC_ELEMENT = prove
 (`!p (c:C ring) h av (s:B ring) hs d e i (M:V group) act f x.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
        group_isomorphism
         (hopf_point_group (padic_integer_ring p,s,c)
            (hs,h o padic_integer_inclusion p) (d,e,i),M) f /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)
               ==> f(hopf_point_action s t q) = act t (f q)) /\
        (!y. y IN group_carrier M ==> group_pow M y p = group_id M) /\
        x IN group_carrier M /\
        (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ av y <= &1
                    ==> av(ring_sub c (t y) y) < &1) /\
               (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                    ==> t z = ring_pow c z n)
               ==> act t x = group_pow M x n)
        ==> x = group_id M`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `GG = hopf_point_group (padic_integer_ring p,s:B ring,c:C ring)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(padic_integer_ring p,c)
                 (u:(num->int->bool)->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,s) (hs:(num->int->bool)->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "car" o SYM o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "onto") (LABEL_TAC "inj"))) THEN
  SUBGOAL_THEN `(f:(B->C)->V) (group_id GG) = group_id M` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (u:(num->int->bool)->C)) /\
          q IN group_carrier GG
          ==> hopf_point_action (s:B ring) t (q:B->C) IN group_carrier GG`
  (LABEL_TAC "actin") THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`]
      HOPF_POINT_ACTION_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[group_action] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. q IN group_carrier GG /\ (f:(B->C)->V) q = x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:V) IN group_carrier M` THEN
    USE_THEN "onto" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:B->C) = group_id GG` SUBST_ALL_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `x:V`)) THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `av:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
    `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`; `i:B->B`;
    `q:B->C`] HOPF_POINTS_PADIC_LOCAL_DUAL_NO_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `q':B->C` THEN DISCH_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`q':B->C`; `p:num`]
        (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "onto" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`q:B->C`; `n:num`]
        (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* With the determinant: let V = k^2 carry a k-linear action of determinant  *)
(* the cyclotomic character, the points of s as above. The determinant       *)
(* pairing makes the Cartier dual of s a model of V again                    *)
(* (FLAT_GALOIS_MODULE_CARTIER_DUAL_PAIRING, as in flattangent.ml's          *)
(* FLAT_GALOIS_MODULE_PADIC_CONNECTED_DUAL_2); this dual is local, so all    *)
(* its points reduce to the counit (LOCAL_INTEGRAL_EXTENSION_POINTS_         *)
(* CONGRUENT), and a point fixed by the inertia group is trivial             *)
(* (HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL). So no x <> 0 of V is fixed by  *)
(* the inertia group (FLAT_PLANE_LOCAL_DUAL_NO_INERTIA_FIXED_VECTOR).        *)
(* ------------------------------------------------------------------------- *)

let FLAT_PLANE_LOCAL_DUAL_NO_INERTIA_FIXED_VECTOR = prove
 (`!p (c:C ring) h av (k:K ring) act (s:B ring) hs d e i f x.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t) /\
                 module_det k (free_module k {j:num | j < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
        group_isomorphism
         (hopf_point_group (padic_integer_ring p,s,c)
           (hs,h o padic_integer_inclusion p) (d,e,i),
          FST(free_module k {j:num | j < 2})) f /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)
               ==> f(hopf_point_action s t q) = act t (f q)) /\
        x IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ av y <= &1
                  ==> av(ring_sub c (t y) y) < &1)
             ==> act t x = x)
        ==> x = group_id(FST(free_module k {j:num | j < 2}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `ring_monomorphism(padic_integer_ring p,c:C ring) u`)) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:K ring`; `c:C ring`; `z:C`]
    FINITE_FIELD_NONTRIVIAL_ADDITIVE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ch:K->C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool`
    STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `bp = \n x:num->K. (ch:K->C)
         (ring_sub k (ring_mul k ((n:num->K) 0) (x 1))
                     (ring_mul k (n 1) (x 0)))` THEN
  MP_TAC(ISPECL [`k:K ring`; `c:C ring`; `ch:K->C`;
                 `bp:(num->K)->(num->K)->C`]
    FREE_MODULE_2_DET_CHARACTER_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "bp" THEN REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
    `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
    `d:B->(B#B->(num->int->bool))->bool`;
    `e:B->(num->int->bool)`;
    `i:B->B`;
    `b:B->bool`;
    `FST(free_module (k:K ring) {j:num | j < 2})`;
    `act:(C->C)->(num->K)->num->K`;
    `FST(free_module (k:K ring) {j:num | j < 2})`;
    `act:(C->C)->(num->K)->num->K`;
    `f:(B->C)->num->K`;
    `bp:(num->K)->(num->K)->C`]
   FLAT_GALOIS_MODULE_CARTIER_DUAL_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                     `c:C ring`; `hs:(num->int->bool)->B`;
                     `u:(num->int->bool)->C`;
                     `d:B->(B#B->(num->int->bool))->bool`;
                     `e:B->(num->int->bool)`;
                     `i:B->B`;
                     `b:B->bool`]
        HOPF_POINTS_CARD_CHAR_0) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
        check (fun th -> is_comb(concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) =
               "group_isomorphism" with Failure _ -> false))) THEN
      MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                     `c:C ring`; `hs:(num->int->bool)->B`;
                     `u:(num->int->bool)->C`;
                     `d:B->(B#B->(num->int->bool))->bool`;
                     `e:B->(num->int->bool)`;
                     `i:B->B`]
        HOPF_POINT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "IMAGE")) (lhs(concl th)))) THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM((fun th ->
        let th1 = SPEC `t:C->C` th in
        let th2 = MP th1 (ASSUME (lhand(concl th1))) in
        MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (CONJUNCT1 th2))) o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `act:(C->C)->(num->K)->num->K`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_det")) (concl th))) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN EXPAND_TAC "bp" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC FREE_MODULE_2_DET_CHARACTER_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`c:C ring`; `z:C`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_0];
        UNDISCH_TAC `(t:C->C) IN group_carrier
                      (galois_group (padic_integer_ring p,c) u)` THEN
        SIMP_TAC[IN_GALOIS_GROUP]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f':((B->num->int->bool)->C)->num->K`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`; `b:B->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:(B->(num->int->bool))->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`]
    RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `sc = cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)` THEN
  ABBREV_TAC
   `hc = \a. RESTRICTION (ring_carrier s)
              (\x. ring_mul (padic_integer_ring p) a
                    ((e:B->(num->int->bool)) x))` THEN
  ABBREV_TAC
   `GD = hopf_point_group
          (padic_integer_ring p,sc:(B->num->int->bool)ring,c:C ring)
          (hc:(num->int->bool)->B->num->int->bool,u:(num->int->bool)->C)
          (cartier_comul (padic_integer_ring p,s) (hs:(num->int->bool)->B),
           (\ph:B->(num->int->bool). ph (ring_1 s)),
           dual_module_map (algebra_module (padic_integer_ring p,s)
              (hs:(num->int->bool)->B)) (i:B->B))` THEN
  ABBREV_TAC
   `PD = hopf_points (padic_integer_ring p,sc:(B->num->int->bool)ring,
                      c:C ring)
          (hc:(num->int->bool)->B->num->int->bool,u:(num->int->bool)->C)` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `bd:(B->(num->int->bool))->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism
     (padic_integer_ring p,sc,padic_integer_ring p) (hc,(\a. a))
     (\ph:B->num->int->bool. ph (ring_1 s))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "hopf_algebra" &&
      free_in `sc:(B->num->int->bool)ring` (concl th))) THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `c:C ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->(num->int->bool). ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "carD" o SYM)
   (LABEL_TAC "idD" o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!t ph. t IN group_carrier(galois_group(padic_integer_ring p,c)
                               (u:(num->int->bool)->C)) /\
           ph IN group_carrier GD
           ==> hopf_point_action (sc:(B->num->int->bool)ring) t
                 (ph:(B->num->int->bool)->C) IN group_carrier GD`
  (LABEL_TAC "actin") THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                   `c:C ring`;
                   `hc:(num->int->bool)->B->(num->int->bool)`;
                   `u:(num->int->bool)->C`]
      HOPF_POINT_ACTION_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[group_action] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `oc = {y | y IN ring_carrier c /\ (av:C->real) y <= &1}` THEN
  ABBREV_TAC `mc = {y | y IN ring_carrier c /\ (av:C->real) y < &1}` THEN
  SUBGOAL_THEN
   `(oc:C->bool) subring_of c /\
    maximal_ideal (subring_generated c oc) (mc:C->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oc"; "mc"] THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL] THEN
    MP_TAC(ISPECL [`c:C ring`; `av:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph. ph IN group_carrier GD
         ==> algebra_homomorphism
              (padic_integer_ring p,sc,subring_generated c oc) (hc,u)
              (ph:(B->num->int->bool)->C)`
  (LABEL_TAC "algD") THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN
    USE_THEN "carD" (SUBST1_TAC o SYM) THEN EXPAND_TAC "PD" THEN
    REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z:B->num->int->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "oc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(ph:(B->num->int->bool)->C) z IN ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`sc:(B->num->int->bool)ring`;
      `hc:(num->int->bool)->B->num->int->bool`] THEN
    ASM_REWRITE_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ideal_generated (padic_integer_ring p)
               {padic_integer_map p (&p)}
        ==> (u:(num->int->bool)->C) a IN mc`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism(padic_integer_ring p,subring_generated c oc)
                       (u:(num->int->bool)->C)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
      EXPAND_TAC "oc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(u:(num->int->bool)->C) a IN ring_carrier c`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated c (oc:C->bool)`;
                   `u:(num->int->bool)->C`; `mc:C->bool`]
      RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}
      SUBSET {a | a IN ring_carrier(padic_integer_ring p) /\
                  (u:(num->int->bool)->C) a IN mc}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `p:num` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
        MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
          concl th = `ring_monomorphism(integer_ring,padic_integer_ring p)
                                       (padic_integer_map p)`)) THEN
      REWRITE_TAC[INTEGER_RING_OF_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    SUBGOAL_THEN
     `(u:(num->int->bool)->C)(ring_of_num (padic_integer_ring p) p) =
      ring_of_num c p`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `av:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th ->
      free_in `GD:((B->num->int->bool)->C)group` (concl th) &&
      is_comb(concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism"
       with Failure _ -> false))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "homD")
   (CONJUNCTS_THEN2 (LABEL_TAC "ontoD") (LABEL_TAC "injD"))) THEN
  SUBGOAL_THEN
   `(f':((B->num->int->bool)->C)->num->K) (group_id GD) =
    group_id(FST(free_module k {j:num | j < 2}))`
  ASSUME_TAC THENL
   [USE_THEN "homD" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q'. q' IN group_carrier GD /\
         (f':((B->num->int->bool)->C)->num->K) q' = x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:num->K) IN group_carrier(FST(free_module k {j:num | j < 2}))` THEN
    USE_THEN "ontoD" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q':(B->num->int->bool)->C) = group_id GD` SUBST_ALL_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `x:num->K`)) THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
             ==> av(ring_sub c (t y) y) < &1)
        ==> hopf_point_action (sc:(B->num->int->bool)ring) t
              (q':(B->num->int->bool)->C) = q'`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN USE_THEN "injD" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier sc
        ==> (av:C->real)
             (ring_sub c ((q':(B->num->int->bool)->C) z)
                         ((u:(num->int->bool)->C) (z (ring_1 (s:B ring)))))
            < &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B->num->int->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->num->int->bool)ring`;
                   `subring_generated c (oc:C->bool)`;
                   `hc:(num->int->bool)->B->num->int->bool`;
                   `u:(num->int->bool)->C`;
                   `\ph:B->num->int->bool. ph (ring_1 s)`;
                   `ideal_generated (padic_integer_ring p)
                      {padic_integer_map p (&p)}`;
                   `mc:C->bool`; `q':(B->num->int->bool)->C`;
                   `group_id GD:(B->num->int->bool)->C`;
                   `z:B->num->int->bool`]
      LOCAL_INTEGRAL_EXTENSION_POINTS_CONGRUENT) THEN
    REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION;
                   MAXIMAL_IMP_PRIME_IDEAL; GROUP_ID];
      ALL_TAC] THEN
    USE_THEN "idD" SUBST1_TAC THEN ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    EXPAND_TAC "mc" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow GD (q':(B->num->int->bool)->C) (p EXP 1) = group_id GD`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXP_1] THEN USE_THEN "injD" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
    USE_THEN "homD" (fun th ->
      MP_TAC(SPECL [`q':(B->num->int->bool)->C`; `p:num`]
        (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
                   `x:num->K`] MODULE_GROUP_POW_RING_CHAR) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `av:C->real`; `sc:(B->num->int->bool)ring`;
    `hc:(num->int->bool)->B->num->int->bool`;
    `cartier_comul (padic_integer_ring p,s) (hs:(num->int->bool)->B)`;
    `\ph:B->(num->int->bool). ph (ring_1 s)`;
    `dual_module_map (algebra_module (padic_integer_ring p,s)
       (hs:(num->int->bool)->B)) (i:B->B)`;
    `bd:(B->(num->int->bool))->bool`; `q':(B->num->int->bool)->C`; `1`]
   HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A stable line. A nontrivial module G0 of exponent p with an action of the *)
(* inertia group, flat over the inertia-fixed integers O, has a subgroup W,  *)
(* not trivial, stable and with no stable subgroup but 1 and W: a stable     *)
(* subgroup of least order. With the restricted action W is flat over O, so  *)
(* it is a line over a finite field Fe of endomorphisms on which the inertia *)
(* group acts by scalars with Raynaud's exponents                            *)
(* (FLAT_GALOIS_MODULE_PADIC_STABLE_LINE).                                   *)
(* ------------------------------------------------------------------------- *)

(* MP of a theorem a1 /\ ... /\ an /\ b ==> c with theorems a1, ..., an.     *)

let PADIC_CONJ_ANTE_MP =
  let pth = TAUT `(a /\ b ==> c) ==> a ==> b ==> c` in
  fun ths th -> rev_itlist (fun a th -> MP (MATCH_MP pth th) a) ths th;;

let FLAT_GALOIS_MODULE_PADIC_STABLE_LINE = prove
 (`!p (c:C ring) h av O (G0:V group) act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ av x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ av y <= &1
                          ==> av(ring_sub c (t y) y) < &1)
                     ==> t x = x} /\
        ~(p = 2) /\
        flat_galois_module (subring_generated c O,c) (\x. x) G0 act /\
        ~(group_carrier G0 = {group_id G0}) /\
        (!x. x IN group_carrier G0 ==> group_pow G0 x p = group_id G0)
        ==> ?W (Fe:(V->V) ring).
              W subgroup_of G0 /\ ~(W = {group_id G0}) /\
              (!t x. t IN group_carrier
                           (galois_group(subring_generated c O,c) (\x. x)) /\
                     x IN W
                     ==> act t x IN W) /\
              (!U. U subgroup_of subgroup_generated G0 W /\
                   (!t x. t IN group_carrier
                                (galois_group(subring_generated c O,c)
                                  (\x. x)) /\
                          x IN U
                          ==> act t x IN U)
                   ==> U = {group_id G0} \/ U = W) /\
              field Fe /\ FINITE(ring_carrier Fe) /\ ring_char Fe = p /\
              module Fe (subgroup_generated G0 W,(\a x. a x)) /\
              (!t. t IN group_carrier
                         (galois_group(subring_generated c O,c) (\x. x))
                   ==> ?sc. sc IN ring_carrier Fe /\
                            !x. x IN W ==> act t x = sc x) /\
              (!io z f.
                   ring_homomorphism
                    (Fe,quotient_ring
                         (subring_generated c
                           {x | x IN ring_carrier c /\ av x <= &1})
                         {x | x IN ring_carrier c /\ av x < &1}) io /\
                   CARD(ring_carrier Fe) = p EXP f /\
                   z IN ring_carrier c /\
                   ring_pow c z (p EXP f - 1) = ring_of_num c p
                   ==> ?a. (!i. a i <= 1) /\
                           !t sc. t IN group_carrier
                                        (galois_group
                                          (subring_generated c O,c)
                                          (\x. x)) /\
                                  sc IN ring_carrier Fe /\
                                  (!x. x IN W ==> act t x = sc x)
                                  ==> io sc =
                                      ring_pow
                                       (quotient_ring
                                         (subring_generated c
                                           {x | x IN ring_carrier c /\
                                                av x <= &1})
                                         {x | x IN ring_carrier c /\
                                              av x < &1})
                                       (tame_character
                                         (c,{x | x IN ring_carrier c /\
                                                 av x <= &1},
                                            {x | x IN ring_carrier c /\
                                                 av x < &1}) z t)
                                       (nsum {i | i < f}
                                             (\i. a i * p EXP i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
   let ths = CONJUNCTS th in
   let hp,rest = chop_list 5 ths in
   let hpo = end_itlist CONJ (hp @ [hd rest]) in
   MAP_EVERY ASSUME_TAC (fst(chop_list 2 hp) @ tl rest) THEN
   ASSUME_TAC(CONJUNCT1(MATCH_MP PADIC_UNIT_BALL_PLACE
     (end_itlist CONJ hp))) THEN
   LABEL_TAC "simple"
    (GEN `M:V group` (PADIC_CONJ_ANTE_MP (hp @ [hd rest; el 1 rest])
      (ISPECL [`p:num`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->C`;
               `av:C->real`; `O:C->bool`; `M:V group`; `act:(C->C)->V->V`]
         FLAT_GALOIS_MODULE_PADIC_SIMPLE_TAME_CHARACTER))) THEN
   MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_DATUM hpo)) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 2; 4; 7]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier
                   (galois_group(subring_generated c O,c) (\x. x))
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(subring_generated c O) /\
                  b IN ring_carrier(subring_generated c O) /\
                  ~(b = ring_0(subring_generated c O)) /\
                  ring_mul c b y = (a:C)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated c O,c) (\x:C. x) /\
    ring_homomorphism(subring_generated c O,c) (\x:C. x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RING_MONOMORPHISM_INCLUSION;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(G0:V group)) /\ abelian_group G0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `G0:V group`; `act:(C->C)->V->V`]
     FLAT_GALOIS_MODULE_FINITE_ABELIAN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier
                (galois_group(subring_generated c O,c) (\x. x)) /\
          x IN group_carrier G0
          ==> (act:(C->C)->V->V) t x IN group_carrier G0`
  (LABEL_TAC "mem") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `G0:V group`; `act:(C->C)->V->V`; `t:C->C`]
     FLAT_GALOIS_MODULE_ACTION_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n U. U subgroup_of (G0:V group) /\ ~(U = {group_id G0}) /\
          (!t x. t IN group_carrier
                       (galois_group(subring_generated c O,c) (\x. x)) /\
                 x IN U
                 ==> (act:(C->C)->V->V) t x IN U) /\
          CARD U = n`
  MP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`CARD(group_carrier(G0:V group))`; `group_carrier(G0:V group)`] THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `W:V->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
        ASSUME_TAC))))
    (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G0 W) = (W:V->bool) /\
    (!x. x IN W ==> x IN group_carrier G0) /\ FINITE W`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM SUBSET];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(G0:V group)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!U. U subgroup_of subgroup_generated G0 (W:V->bool) /\
        (!t x. t IN group_carrier
                     (galois_group(subring_generated c O,c) (\x. x)) /\
               x IN U
               ==> (act:(C->C)->V->V) t x IN U)
        ==> U = {group_id G0} \/ U = W`
  (LABEL_TAC "irr") THENL
   [X_GEN_TAC `U:V->bool` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `U = {group_id (G0:V group)}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    USE_THEN "min" (MP_TAC o SPEC `CARD(U:V->bool)`) THEN
    MLFW_ASM_REWRITE_TAC "min" [] THEN
    EXISTS_TAC `U:V->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `flat_galois_module (subring_generated c O,c) (\x. x)
      (subgroup_generated G0 (W:V->bool)) (act:(C->C)->V->V)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `G0:V group`; `act:(C->C)->V->V`;
      `subgroup_generated G0 (W:V->bool)`; `act:(C->C)->V->V`; `\x:V. x`]
     FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_MONOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  USE_THEN "simple" (MP_TAC o SPEC `subgroup_generated G0 (W:V->bool)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                    GROUP_POW_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fe:(V->V) ring` (STRIP_ASSUME_TAC o
    REWRITE_RULE[ASSUME
     `group_carrier(subgroup_generated G0 W) = (W:V->bool)`])) THEN
  MAP_EVERY EXISTS_TAC [`W:V->bool`; `Fe:(V->V) ring`] THEN
  ASM_SIMP_TAC[module_def; ABELIAN_SUBGROUP_GENERATED]);;

(* ========================================================================= *)
(* The structure of the plane and the inertia type.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The structure of the plane. Under the antecedents of the bound with the   *)
(* determinant, V = k^2 has a subgroup W, stable under the inertia group and *)
(* a module over a field Fe of maps of characteristic p, and an embedding io *)
(* of Fe in the residue field, such that every inertia element t acts on W   *)
(* by a scalar sc with io sc = (the residue of t z0 / z0)^j, j = 1 or j = p; *)
(* the conjugate of t by a Frobenius element acts by sc^p; and some inertia  *)
(* element has no scalar fixed by the Frobenius map                          *)
(* (PADIC_UNIPOTENT_FLAT_INERTIA_LINE).                                      *)
(*                                                                           *)
(* Proof. V is flat over the inertia-fixed integers, so it has a stable line *)
(* W over a finite field Fe with Raynaud's exponents, Fe of p^f elements. An *)
(* inertia element and its two conjugates by a Frobenius element have the    *)
(* same trace and determinant on V and act on W by sc, sc^p, sc^(p^2), so    *)
(* sc^(p^2) = sc; W is simple, so every element of Fe is fixed by the square *)
(* of the Frobenius map and f <= 2. The exponent sum a_i p^i is not 0: the   *)
(* inertia group fixes no vector but 0, the Cartier dual of V being local    *)
(* with the determinant pairing; and it is not (p^f - 1) / (p - 1): no       *)
(* vector but 0 has the inertia group acting by the cyclotomic character.    *)
(* That excludes f = 1, and for f = 2 it leaves the exponents 1 and p.       *)
(* ------------------------------------------------------------------------- *)

let EXP_SUB_1_DIV_SUB_1_LEVELS = prove
 (`!p. 2 <= p
       ==> (p EXP 1 - 1) DIV (p - 1) = 1 /\
           (p EXP 2 - 1) DIV (p - 1) = p + 1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXP_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIV_REFL THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p EXP 2 - 1 = (p - 1) * (p + 1)` SUBST1_TAC THENL
   [SUBGOAL_THEN `?q. p = q + 1` (X_CHOOSE_THEN `q:num` SUBST1_TAC) THENL
     [EXISTS_TAC `p - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_2; ADD_SUB] THEN ARITH_TAC;
    MATCH_MP_TAC DIV_MULT THEN ASM_ARITH_TAC]);;

let NSUM_DIGITS_LEVELS = prove
 (`!(a:num->num) p.
        nsum {i | i < 1} (\i. a i * p EXP i) = a 0 /\
        nsum {i | i < 2} (\i. a i * p EXP i) = a 0 + a 1 * p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NUMSEG_LT; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  REWRITE_TAC[EXP; EXP_1; MULT_CLAUSES]);;

(* Specialization of the first n bound variables to themselves.              *)

let PADIC_SPEC_SAME n th =
  funpow n (fun th -> SPEC (fst(dest_forall(concl th))) th) th;;

let PADIC_UNIPOTENT_FLAT_INERTIA_LINE = prove
 (`!p (c:C ring) h av (k:K ring) act z0.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < 2}) act /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_det k (free_module k {i:num | i < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        (?(s:(num->num->int->bool)ring) hs d e i f.
           hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
           hopf_cocommutative (padic_integer_ring p,s) hs d /\
           finite_algebra (padic_integer_ring p,s) hs /\
           flat_algebra (padic_integer_ring p,s) hs /\
           local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
           group_isomorphism
            (hopf_point_group (padic_integer_ring p,s,c)
               (hs,h o padic_integer_inclusion p) (d,e,i),
             FST(free_module k {i:num | i < 2})) f /\
           !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                 q IN hopf_points (padic_integer_ring p,s,c)
                       (hs,h o padic_integer_inclusion p)
                 ==> f(hopf_point_action s t q) = act t (f q)) /\
        z0 IN ring_carrier c /\
        ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p
        ==> ?W (Fe:((num->K)->num->K)ring) io j.
              W subgroup_of FST(free_module k {i:num | i < 2}) /\
              ~(W = {group_id(FST(free_module k {i:num | i < 2}))}) /\
              field Fe /\ ring_char Fe = p /\
              module Fe
               (subgroup_generated (FST(free_module k {i:num | i < 2})) W,
                (\a x. a x)) /\
              ring_monomorphism
               (Fe,quotient_ring
                    (subring_generated c
                      {x | x IN ring_carrier c /\ av x <= &1})
                    {x | x IN ring_carrier c /\ av x < &1}) io /\
              (j = 1 \/ j = p) /\
              (!t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ av y <= &1
                        ==> av(ring_sub c (t y) y) < &1)
                   ==> ?sc. sc IN ring_carrier Fe /\
                            (!x. x IN W ==> act t x = sc x) /\
                            io sc =
                            ring_pow
                             (quotient_ring
                               (subring_generated c
                                 {x | x IN ring_carrier c /\ av x <= &1})
                               {x | x IN ring_carrier c /\ av x < &1})
                             (tame_character
                               (c,{x | x IN ring_carrier c /\ av x <= &1},
                                  {x | x IN ring_carrier c /\ av x < &1})
                               z0 t) j) /\
              (!fb t sc.
                   fb IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                   (!y m. y IN ring_carrier c /\ ~(p divides m) /\
                          ring_pow c y m = ring_1 c
                          ==> fb y = ring_pow c y p) /\
                   t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ av y <= &1
                        ==> av(ring_sub c (t y) y) < &1) /\
                   sc IN ring_carrier Fe /\
                   (!x. x IN W ==> act t x = sc x)
                   ==> !x. x IN W
                           ==> act (fb o t o inverse fb) x =
                               ring_pow Fe sc p x) /\
              (?t0. t0 IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ av y <= &1
                         ==> av(ring_sub c (t0 y) y) < &1) /\
                    !sc. sc IN ring_carrier Fe /\
                         (!x. x IN W ==> act t0 x = sc x)
                         ==> ~(ring_pow Fe sc p = sc))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp = el 0 ths :: fst(chop_list 4 (snd(chop_list 2 ths))) in
    let hp2 = el 0 ths :: el 1 ths :: tl hp in
    let otm =
     `{x | x IN ring_carrier c /\ (av:C->real) x <= &1 /\
           !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                 ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ av y <= &1
                    ==> av(ring_sub c (t y) y) < &1)
               ==> t x = x}` in
    let hpo = end_itlist CONJ (hp @ [REFL otm]) in
    let gen4 = ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `av:C->real`] in
    let ity = INST_TYPE [`:num->num->int->bool`,`:B`; `:num->K`,`:V`] in
    STRIP_ASSUME_TAC(el 11 ths) THEN
    MAP_EVERY ASSUME_TAC
     (fst(chop_list 4 ths) @ fst(chop_list 4 (snd(chop_list 6 ths))) @
      snd(chop_list 12 ths)) THEN
    LABEL_TAC "deth" (el 10 ths) THEN
    LABEL_TAC "ratio" (REWRITE_RULE hp (gen4 PADIC_INERTIA_TAME_RATIO)) THEN
    LABEL_TAC "tfc"
     (REWRITE_RULE hp (gen4 PADIC_TAME_CHARACTER_FROBENIUS_CONJUGATE)) THEN
    LABEL_TAC "cyc"
     (REWRITE_RULE hp (gen4 PADIC_TAME_CHARACTER_POW_CYCLOTOMIC)) THEN
    LABEL_TAC "nocyc"
     (PADIC_SPEC_SAME 1 (ISPECL
       [`FST(free_module (k:K ring) {i:num | i < 2})`;
        `act:(C->C)->(num->K)->num->K`]
       (PADIC_SPEC_SAME 5 (REWRITE_RULE hp2
         (gen4 (ity HOPF_MODEL_LOCAL_DUAL_NO_CYCLOTOMIC_ELEMENT)))))) THEN
    LABEL_TAC "nofix"
     (PADIC_SPEC_SAME 6 (REWRITE_RULE (hp2 @ [el 6 ths; el 7 ths; el 8 ths])
       (ISPECL
         [`p:num`; `c:C ring`;
          `h:((num->int->bool)#(num->int->bool)->bool)->C`; `av:C->real`;
          `k:K ring`; `act:(C->C)->(num->K)->num->K`]
         (ity FLAT_PLANE_LOCAL_DUAL_NO_INERTIA_FIXED_VECTOR)))) THEN
    MP_TAC(MATCH_MP PADIC_GALOIS_FROBENIUS_ELEMENT
      (end_itlist CONJ [el 0 ths; el 2 ths; el 3 ths])) THEN
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    MP_TAC(PADIC_CONJ_ANTE_MP (hp @ [REFL otm; el 1 ths])
      (ISPECL
        [`p:num`; `c:C ring`;
         `h:((num->int->bool)#(num->int->bool)->bool)->C`; `av:C->real`;
         otm; `FST(free_module (k:K ring) {i:num | i < 2})`;
         `act:(C->C)->(num->K)->num->K`]
        FLAT_GALOIS_MODULE_PADIC_STABLE_LINE)) THEN
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_INTEGERS hpo) THEN
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_DATUM hpo) THEN
    SPEC_TAC(otm,`O:C->bool`) THEN GEN_TAC) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 2 l) THEN
    LABEL_TAC "galO" (el 9 l)) THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  DISCH_THEN(LABEL_TAC "line") THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `fb0:C->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob0"))) THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) =
    galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p)`
  SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    let l' = CONJUNCTS(GEN_REWRITE_RULE I [group_module] th) in
    ASSUME_TAC(el 0 l) THEN
    LABEL_TAC "amem" (el 1 l) THEN
    LABEL_TAC "aid" (REWRITE_RULE[CONJUNCT2 GALOIS_GROUP] (el 2 l)) THEN
    LABEL_TAC "amul" (REWRITE_RULE[CONJUNCT2 GALOIS_GROUP] (el 3 l)) THEN
    ASSUME_TAC(el 1 l') THEN
    LABEL_TAC "ahom" (el 2 l')) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> group_pow (FST(free_module k {i:num | i < 2})) x p =
            group_id(FST(free_module k {i:num | i < 2}))`
  (LABEL_TAC "expp") THENL
   [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `x:num->K`] MODULE_GROUP_POW_RING_CHAR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `flat_galois_module (subring_generated c O,c) (\x. x)
      (FST(free_module (k:K ring) {i:num | i < 2}))
      (act:(C->C)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `subring_generated c (O:C->bool)`; `c:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `\x:C. x`; `FST(free_module (k:K ring) {i:num | i < 2})`;
      `act:(C->C)->(num->K)->num->K`]
     FLAT_GALOIS_MODULE_BASE_CHANGE) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`]
        PADIC_INTEGER_RING_EMBEDDED) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[flat_galois_module] THEN
      MAP_EVERY EXISTS_TAC
       [`s:(num->num->int->bool)ring`;
        `hs:(num->int->bool)->num->num->int->bool`;
        `d:(num->num->int->bool)->
           ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->
           bool`;
        `e:(num->num->int->bool)->num->int->bool`;
        `i:(num->num->int->bool)->num->num->int->bool`;
        `f:((num->num->int->bool)->C)->num->K`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "line" MP_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(last(CONJUNCTS(ISPEC `k:K ring` FREE_MODULE_2_CLOSED))) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
    ASM_REWRITE_TAC[ARITH; IN_SING] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th0 ->
      MP_TAC(AP_THM (TRANS th0 (SYM th1)) `0`))) THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(num->K)->bool`
   (X_CHOOSE_THEN `Fe:((num->K)->num->K)ring`
     (CONJUNCTS_THEN2 (LABEL_TAC "wsub") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "stab") (CONJUNCTS_THEN2 (LABEL_TAC "irr")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fmod")
         (CONJUNCTS_THEN2 (LABEL_TAC "scal") (LABEL_TAC "line")))))))))))) THEN
  REMOVE_THEN "galO" (fun th ->
    MAP_EVERY (fun l ->
      REMOVE_THEN l (LABEL_TAC l o REWRITE_RULE[th; GSYM CONJ_ASSOC]))
     ["stab"; "irr"; "scal"; "line"]) THEN
  FIELD_LINE_MODULE_TAC THEN
  SUBGOAL_THEN
   `!x. x IN W
        ==> x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  (LABEL_TAC "WV") THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e0:num->K.
        e0 IN W /\ ~(e0 = group_id(FST(free_module k {i:num | i < 2})))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    UNDISCH_TAC
     `~(W = {group_id(FST(free_module (k:K ring) {i:num | i < 2}))})` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e0:num->K) IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  ASSUME_TAC THENL
   [USE_THEN "WV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?io. ring_monomorphism
          (Fe,quotient_ring (subring_generated c v) m)
          (io:((num->K)->num->K)->C->bool)`
  (X_CHOOSE_TAC `io:((num->K)->num->K)->C->bool`) THENL
   [MATCH_MP_TAC FINITE_FIELD_EMBEDS_ALGEBRAICALLY_CLOSED THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `Fe:((num->K)->num->K)ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fl:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPECL [`p:num`; `fl:num`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `2`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_of_num c p:C`; `p EXP fl - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `zq:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(zq:C = ring_0 c) /\ ~(z0:C = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `ring_pow c (zq:C) (p EXP fl - 1) = ring_of_num c p`;
      UNDISCH_TAC `ring_pow c (z0:C) (p EXP 2 - 1) = ring_of_num c p`] THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  USE_THEN "line" (MP_TAC o SPECL
   [`io:((num->K)->num->K)->C->bool`; `zq:C`; `fl:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dg:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "dgb") (LABEL_TAC "dig"))) THEN
  SUBGOAL_THEN
   `!z t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p)) /\
          z IN ring_carrier c /\ ~(z = ring_0 c)
          ==> tame_character (c,v,m) z t IN
              ring_carrier(quotient_ring (subring_generated c v) m)`
  (LABEL_TAC "tamec") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ratio" (MP_TAC o SPECL [`t:C->C`; `z:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o CONJUNCT1))) THEN
    MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`]
      MLFW_COSET_CLAUSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(last(CONJUNCTS th))) THEN
    PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fb t sc.
        fb IN group_carrier(galois_group(padic_integer_ring p,c)
               ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                padic_integer_inclusion p)) /\
        (!y m. y IN ring_carrier c /\ ~(p divides m) /\
               ring_pow c y m = ring_1 c
               ==> fb y = ring_pow c y p) /\
        t IN group_carrier(galois_group(padic_integer_ring p,c)
              (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
             ==> av(ring_sub c (t y) y) < &1) /\
        sc IN ring_carrier Fe /\
        (!x. x IN W ==> (act:(C->C)->(num->K)->num->K) t x = sc x)
        ==> fb o t o inverse fb IN
            group_carrier(galois_group(padic_integer_ring p,c)
              (h o padic_integer_inclusion p)) /\
            (!y. y IN ring_carrier c /\ av y <= &1
                 ==> av(ring_sub c ((fb o t o inverse fb) y) y) < &1) /\
            (!u. u IN group_carrier(FST(free_module k {i:num | i < 2}))
                 ==> act (fb o t o inverse fb) (act fb u) =
                     act fb (act t u)) /\
            (!x. x IN W
                 ==> act (fb o t o inverse fb) x = ring_pow Fe sc p x)`
  (LABEL_TAC "conj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `c:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`;
      `act:(C->C)->(num->K)->num->K`; `fb:C->C`; `t:C->C`]
     GALOIS_GROUP_CONJUGATE_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `t' = (fb:C->C) o (t:C->C) o inverse fb` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "arel"))) THEN
    USE_THEN "tfc" (MP_TAC o SPECL
     [`fb:C->C`; `t:C->C`; `t':C->C`; `zq:C`; `p EXP fl - 1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "scal" (MP_TAC o SPEC `t':C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sc':(num->K)->num->K`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s'"))) THEN
    SUBGOAL_THEN `ring_pow Fe (sc:(num->K)->num->K) p = sc'`
    SUBST1_TAC THENL [ALL_TAC; USE_THEN "s'" ACCEPT_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`Fe:((num->K)->num->K)ring`;
      `quotient_ring (subring_generated c v) (m:C->bool)`;
      `io:((num->K)->num->K)->C->bool`;
      `sc:(num->K)->num->K`; `sc':(num->K)->num->K`;
      `tame_character (c,v,m) (zq:C) (t:C->C)`;
      `nsum {i | i < fl} (\i. (dg:num->num) i * p EXP i)`; `p:num`]
     RING_MONOMORPHISM_POW_POW_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "tamec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "dig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "dig" (MP_TAC o SPECL [`t':C->C`; `sc':(num->K)->num->K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
     (free_module k {i:num | i < 2},free_module k {i | i < 2})
     ((act:(C->C)->(num->K)->num->K) fb0)`
  ASSUME_TAC THENL
   [USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> ?u. u IN group_carrier
                      (FST(free_module (k:K ring) {i:num | i < 2})) /\
                (act:(C->C)->(num->K)->num->K) fb0 u = w`
  (LABEL_TAC "onto") THENL
   [X_GEN_TAC `w:num->K` THEN DISCH_TAC THEN
    EXISTS_TAC `(act:(C->C)->(num->K)->num->K) (inverse (fb0:C->C)) w` THEN
    SUBGOAL_THEN
     `inverse (fb0:C->C) IN
      group_carrier(galois_group(padic_integer_ring p,c)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "amem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(act:(C->C)->(num->K)->num->K) ((fb0:C->C) o inverse fb0) w` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(fb0:C->C) o inverse fb0 = I` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
        rand(rator(concl th)) = `fb0:C->C`)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[];
      USE_THEN "aid" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `Fe:((num->K)->num->K)ring`; `W:(num->K)->bool`;
    `{t:C->C | t IN group_carrier(galois_group(padic_integer_ring p,c)
                 ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                    ==> av(ring_sub c (t y) y) < &1)}`;
    `act:(C->C)->(num->K)->num->K`;
    `(act:(C->C)->(num->K)->num->K) fb0`]
   FREE_MODULE_2_CONJUGATE_SCALARS_FROBENIUS) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "ahom" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `sc:(num->K)->num->K`] THEN STRIP_TAC THEN
    EXISTS_TAC `(fb0:C->C) o (t:C->C) o inverse fb0` THEN
    USE_THEN "conj" (MP_TAC o SPECL
     [`fb0:C->C`; `t:C->C`; `sc:(num->K)->num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "sfix")] THEN
  MP_TAC(ISPECL
   [`Fe:((num->K)->num->K)ring`;
    `subgroup_generated (FST(free_module (k:K ring) {i:num | i < 2}))
                        (W:(num->K)->bool)`;
    `\(a:(num->K)->num->K) (x:num->K). a x`; `e0:num->K`;
    `{t:C->C | t IN group_carrier(galois_group(padic_integer_ring p,c)
                 ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                    ==> av(ring_sub c (t y) y) < &1)}`;
    `act:(C->C)->(num->K)->num->K`; `2`]
   FIELD_MODULE_SIMPLE_SCALARS_FROBENIUS) THEN
  USE_THEN "wsub" (fun th ->
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC;
                    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th;
                    CONJUNCT2 SUBGROUP_GENERATED]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "scal" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sc:(num->K)->num->K` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sfix" MATCH_MP_TAC THEN EXISTS_TAC `t:C->C` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "fix2")] THEN
  SUBGOAL_THEN `fl = 1 \/ fl = 2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Fe:((num->K)->num->K)ring`; `2`]
      FINITE_FIELD_FROBENIUS_FIXED_CARD_LE) THEN
    ASM_REWRITE_TAC[ARITH_EQ; LE_EXP] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!zz J. zz IN ring_carrier c /\ ~(zz = ring_0 c) /\
           (!t sc. t IN group_carrier(galois_group(padic_integer_ring p,c)
                         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                          padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                        ==> av(ring_sub c (t y) y) < &1) /\
                   sc IN ring_carrier Fe /\
                   (!x. x IN W
                        ==> (act:(C->C)->(num->K)->num->K) t x = sc x)
                   ==> (io:((num->K)->num->K)->C->bool) sc =
                       ring_pow (quotient_ring (subring_generated c v) m)
                         (tame_character (c,v,m) zz t) J)
           ==> ~(J = 0)`
  (LABEL_TAC "nz") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(e0 = group_id(FST(free_module (k:K ring) {i:num | i < 2})))` THEN
    REWRITE_TAC[] THEN USE_THEN "nofix" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "ahom" MATCH_MP_TAC; USE_THEN "deth" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "scal" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sc:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `sc = ring_1 (Fe:((num->K)->num->K)ring)`
    SUBST_ALL_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `sc:(num->K)->num->K`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun u -> u = `zz:C`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJUNCT1 ring_pow] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `e0:num->K` th) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "mone" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!zz ff J.
        1 <= ff /\ zz IN ring_carrier c /\
        ring_pow c zz (p EXP ff - 1) = ring_of_num c p /\
        (!t sc. t IN group_carrier(galois_group(padic_integer_ring p,c)
                      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                       padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                     ==> av(ring_sub c (t y) y) < &1) /\
                sc IN ring_carrier Fe /\
                (!x. x IN W
                     ==> (act:(C->C)->(num->K)->num->K) t x = sc x)
                ==> (io:((num->K)->num->K)->C->bool) sc =
                    ring_pow (quotient_ring (subring_generated c v) m)
                      (tame_character (c,v,m) zz t) J)
        ==> ~(J = (p EXP ff - 1) DIV (p - 1))`
  (LABEL_TAC "nc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(e0 = group_id(FST(free_module (k:K ring) {i:num | i < 2})))` THEN
    REWRITE_TAC[] THEN USE_THEN "nocyc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
    USE_THEN "scal" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sc:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `sc = ring_of_num (Fe:((num->K)->num->K)ring) n`
    SUBST_ALL_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `sc:(num->K)->num->K`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun u -> u = `zz:C`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
      USE_THEN "cyc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `e0:num->K` th) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "mnum" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` EXP_SUB_1_DIV_SUB_1_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fl = 2` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
    USE_THEN "nz" (MP_TAC o SPECL
     [`zq:C`; `nsum {i | i < 1} (\i. (dg:num->num) i * p EXP i)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "nc" (MP_TAC o SPECL
     [`zq:C`; `1`; `nsum {i | i < 1} (\i. (dg:num->num) i * p EXP i)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NSUM_DIGITS_LEVELS] THEN
    USE_THEN "dgb" (MP_TAC o SPEC `0`) THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "line" (MP_TAC o SPECL
   [`io:((num->K)->num->K)->C->bool`; `z0:C`; `2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dh:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "dhb") (LABEL_TAC "dih"))) THEN
  ABBREV_TAC `j = nsum {i | i < 2} (\i. (dh:num->num) i * p EXP i)` THEN
  SUBGOAL_THEN `j = 1 \/ j = p` ASSUME_TAC THENL
   [USE_THEN "nz" (MP_TAC o SPECL [`z0:C`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "nc" (MP_TAC o SPECL [`z0:C`; `2`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_LE; ARITH_LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "j" THEN
    REWRITE_TAC[NSUM_DIGITS_LEVELS] THEN
    USE_THEN "dhb" (fun th ->
      MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)) THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `n <= 1 ==> n = 0 \/ n = 1`)) THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `n <= 1 ==> n = 0 \/ n = 1`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t0. t0 IN group_carrier(galois_group(padic_integer_ring p,c)
               ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                padic_integer_inclusion p)) /\
         (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
              ==> av(ring_sub c (t0 y) y) < &1) /\
         !sc. sc IN ring_carrier Fe /\
              (!x. x IN W ==> (act:(C->C)->(num->K)->num->K) t0 x = sc x)
              ==> ~(ring_pow Fe sc p = sc)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(!a. a IN ring_carrier (Fe:((num->K)->num->K)ring)
            ==> ring_pow Fe a p = a)`
    MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`Fe:((num->K)->num->K)ring`; `1`]
        FINITE_FIELD_FROBENIUS_FIXED_CARD_LE) THEN
      ASM_REWRITE_TAC[ARITH_EQ; EXP_1] THEN
      MP_TAC(SPECL [`p:num`; `2`; `1`] LE_EXP) THEN
      REWRITE_TAC[EXP_1] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`Fe:((num->K)->num->K)ring`;
      `subgroup_generated (FST(free_module (k:K ring) {i:num | i < 2}))
                          (W:(num->K)->bool)`;
      `\(a:(num->K)->num->K) (x:num->K). a x`; `e0:num->K`;
      `{t:C->C | t IN group_carrier(galois_group(padic_integer_ring p,c)
                   ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                      ==> av(ring_sub c (t y) y) < &1)}`;
      `act:(C->C)->(num->K)->num->K`; `1`]
     FIELD_MODULE_SIMPLE_SCALARS_FROBENIUS) THEN
    USE_THEN "wsub" (fun th ->
      ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC; EXP_1;
                      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th;
                      CONJUNCT2 SUBGROUP_GENERATED]) THEN
    MATCH_MP_TAC(TAUT `(~a ==> c) ==> (a ==> b) ==> ~b ==> c`) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `sc:(num->K)->num->K` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sc:(num->K)->num->K`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`W:(num->K)->bool`; `Fe:((num->K)->num->K)ring`;
    `io:((num->K)->num->K)->C->bool`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "scal" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sc:(num->K)->num->K` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "conj" (MP_TAC o SPECL
     [`fb:C->C`; `t:C->C`; `sc:(num->K)->num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[];
    EXISTS_TAC `t0:C->C` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The inertia type. With the line W of the structure theorem: an inertia    *)
(* element t with t z0 = z0 has scalar 1 on W, and the set of these elements *)
(* is stable under conjugation by a Frobenius element, so they fix V         *)
(* pointwise (FREE_MODULE_2_LINE_FIXED_VECTORS). For sg in the inertia group *)
(* with sg z0 = a z0 the scalar x of sg on W has x x^p = a^(p + 1) and       *)
(* x + x^p = a + a^p as residues, the first the cyclotomic character of sg,  *)
(* which is the determinant; so the trace is a + a^p                         *)
(* (FREE_MODULE_2_TRACE_OF_LINE_SCALAR).                                     *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIPOTENT_FLAT_INERTIA_TYPE = prove
 (`!p (c:C ring) h av (k:K ring) act z0.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < 2}) act /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_det k (free_module k {i:num | i < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        (?(s:(num->num->int->bool)ring) hs d e i f.
           hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
           hopf_cocommutative (padic_integer_ring p,s) hs d /\
           finite_algebra (padic_integer_ring p,s) hs /\
           flat_algebra (padic_integer_ring p,s) hs /\
           local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
           group_isomorphism
            (hopf_point_group (padic_integer_ring p,s,c)
               (hs,h o padic_integer_inclusion p) (d,e,i),
             FST(free_module k {i:num | i < 2})) f /\
           !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                 q IN hopf_points (padic_integer_ring p,s,c)
                       (hs,h o padic_integer_inclusion p)
                 ==> f(hopf_point_action s t q) = act t (f q)) /\
        z0 IN ring_carrier c /\
        ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p
        ==> (!t x. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ av y <= &1
                        ==> av(ring_sub c (t y) y) < &1) /\
                   t z0 = z0 /\
                   x IN group_carrier(FST(free_module k {i:num | i < 2}))
                   ==> act t x = x) /\
            (!sg a n.
                   sg IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ av y <= &1
                        ==> av(ring_sub c (sg y) y) < &1) /\
                   a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
                   av(ring_sub c (ring_of_num c n)
                        (ring_add c a (ring_pow c a p))) < &1
                   ==> module_trace k (free_module k {i:num | i < 2})
                         (act sg) =
                       ring_of_num k n) /\
            (!sg a n.
                   sg IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ av y <= &1
                        ==> av(ring_sub c (sg y) y) < &1) /\
                   a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
                   av(ring_sub c (ring_of_num c n)
                        (ring_pow c a (p + 1))) < &1
                   ==> module_det k (free_module k {i:num | i < 2})
                         (act sg) =
                       ring_of_num k n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp = el 0 ths :: fst(chop_list 4 (snd(chop_list 2 ths))) in
    let gen4 = ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `av:C->real`] in
    MAP_EVERY ASSUME_TAC
     (el 0 ths :: el 2 ths :: el 3 ths ::
      fst(chop_list 4 (snd(chop_list 6 ths))) @ snd(chop_list 12 ths)) THEN
    LABEL_TAC "deth" (el 10 ths) THEN
    LABEL_TAC "ratc"
     (REWRITE_RULE hp (gen4 PADIC_INERTIA_TAME_RATIO_CONJUGATE)) THEN
    LABEL_TAC "tfc"
     (REWRITE_RULE hp (gen4 PADIC_TAME_CHARACTER_FROBENIUS_CONJUGATE)) THEN
    LABEL_TAC "cych"
     (REWRITE_RULE hp
       (gen4 PADIC_TAME_CHARACTER_POW_CYCLOTOMIC_CHARACTER)) THEN
    LABEL_TAC "resn" (REWRITE_RULE hp (gen4 PADIC_UNIT_BALL_COSET_OF_NUM)) THEN
    LABEL_TAC "resa" (REWRITE_RULE hp (gen4 PADIC_TAME_CHARACTER_SCALAR)) THEN
    MP_TAC(MATCH_MP PADIC_UNIPOTENT_FLAT_INERTIA_LINE th) THEN
    MP_TAC(MATCH_MP PADIC_GALOIS_FROBENIUS_ELEMENT
      (end_itlist CONJ [el 0 ths; el 2 ths; el 3 ths])) THEN
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp))) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:C->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob"))) THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) =
    galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p)`
  SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    let l' = CONJUNCTS(GEN_REWRITE_RULE I [group_module] th) in
    LABEL_TAC "amem" (el 1 l) THEN
    LABEL_TAC "aid0" (el 6 l) THEN
    ASSUME_TAC(el 1 l') THEN
    LABEL_TAC "ahom" (el 2 l')) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(num->K)->bool`
   (X_CHOOSE_THEN `Fe:((num->K)->num->K)ring`
    (X_CHOOSE_THEN `io:((num->K)->num->K)->C->bool`
     (X_CHOOSE_THEN `j:num`
      (CONJUNCTS_THEN2 (LABEL_TAC "wsub") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "fmod") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "jc") (CONJUNCTS_THEN2 (LABEL_TAC "sform")
          (CONJUNCTS_THEN2 (LABEL_TAC "crule")
            (X_CHOOSE_THEN `t0:C->C` STRIP_ASSUME_TAC)))))))))))))) THEN
  FIELD_LINE_MODULE_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPECL [`p:num`; `2`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` EXP_SUB_1_DIV_SUB_1_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `~(p EXP 2 = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(z0:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (z0:C) (p EXP 2 - 1) = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`]
    MLFW_COSET_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cos")] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ioinj")) THEN
  SUBGOAL_THEN
   `integral_domain(quotient_ring (subring_generated c v) (m:C->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse (fb:C->C) IN
    group_carrier(galois_group(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> (act:(C->C)->(num->K)->num->K) (inverse fb) (act fb u) = u /\
            act fb (act (inverse fb) u) = u`
  (LABEL_TAC "fbinv") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `c:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`;
      `act:(C->C)->(num->K)->num->K`; `fb:C->C`; `u:num->K`]
     GALOIS_GROUP_ACTION_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
     (free_module k {i:num | i < 2},free_module k {i | i < 2})
     ((act:(C->C)->(num->K)->num->K) fb)`
  ASSUME_TAC THENL
   [USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
        (act:(C->C)->(num->K)->num->K) fb u =
        group_id(FST(free_module k {i:num | i < 2}))
        ==> u = group_id(FST(free_module k {i:num | i < 2}))`
  (LABEL_TAC "fbinj") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "fbinv" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME
     `(u:num->K) IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "aid0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg a. sg IN group_carrier(galois_group(padic_integer_ring p,c)
                  ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p)) /\
           a IN ring_carrier c /\ sg z0 = ring_mul c a z0
           ==> a IN v /\ ring_pow c a (p EXP 2) = a /\
               ~(ring_coset (subring_generated c v) m a =
                 ring_0(quotient_ring (subring_generated c v) m)) /\
               tame_character (c,v,m) z0 sg =
               ring_coset (subring_generated c v) m a`
  (LABEL_TAC "sgf") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "resa" (MP_TAC o SPECL
     [`sg:C->C`; `z0:C`; `a:C`; `p EXP 2 - 1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(a:C) IN v` ASSUME_TAC THENL
     [PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLFW_POW_SUB1 THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`; `a:C`]
        RING_COSET_EQ_IDEAL) THEN
      MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`]
        QUOTIENT_RING_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN PADIC_BALL_UNFOLD_TAC "m" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[REAL_LT_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg a. sg IN group_carrier(galois_group(padic_integer_ring p,c)
                  ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p)) /\
           (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                ==> av(ring_sub c (sg y) y) < &1) /\
           a IN ring_carrier c /\ sg z0 = ring_mul c a z0
           ==> ?N. module_det k (free_module k {i:num | i < 2})
                     ((act:(C->C)->(num->K)->num->K) sg) =
                   ring_of_num k N /\
                   ring_pow (quotient_ring (subring_generated c v) m)
                     (ring_coset (subring_generated c v) m a) (p + 1) =
                   ring_of_num (quotient_ring (subring_generated c v) m) N`
  (LABEL_TAC "sgd") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "sgf" (MP_TAC o SPECL [`sg:C->C`; `a:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    USE_THEN "cych" (MP_TAC o SPECL [`2`; `z0:C`; `sg:C->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_LE; ARITH_LT]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "deth" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(sg:C->C) IN
      group_carrier(galois_group(padic_integer_ring p,c)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p))`))) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `Fe:((num->K)->num->K)ring`; `W:(num->K)->bool`;
      `{t:C->C | t IN group_carrier(galois_group(padic_integer_ring p,c)
                   ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                      ==> av(ring_sub c (t y) y) < &1)}`;
      `{t:C->C | t IN group_carrier(galois_group(padic_integer_ring p,c)
                   ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                      ==> av(ring_sub c (t y) y) < &1) /\
                 t z0 = z0}`;
      `act:(C->C)->(num->K)->num->K`;
      `(act:(C->C)->(num->K)->num->K) fb`; `t0:C->C`]
     FREE_MODULE_2_LINE_FIXED_VECTORS) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun th ->
        REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[])] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "ahom" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      USE_THEN "sform" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `sc:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `sc = ring_1 (Fe:((num->K)->num->K)ring)`
      SUBST_ALL_TAC THENL
       [USE_THEN "ioinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1] THEN
        USE_THEN "sgf" (MP_TAC o SPECL [`t:C->C`; `ring_1 c:C`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[RING_1] THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC RING_MUL_LID THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
        USE_THEN "cos" (fun th ->
          REWRITE_TAC[el 4 (CONJUNCTS th); RING_POW_ONE]) THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `x:num->K` th) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
        DISCH_THEN SUBST1_TAC THEN USE_THEN "mone" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      ABBREV_TAC `s = inverse (fb:C->C)` THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `c:C ring`;
        `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p`;
        `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`;
        `act:(C->C)->(num->K)->num->K`; `s:C->C`; `t:C->C`]
       GALOIS_GROUP_CONJUGATE_ACTION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `t' = (s:C->C) o (t:C->C) o inverse s` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "arel"))) THEN
      EXISTS_TAC `t':C->C` THEN
      USE_THEN "ratc" (MP_TAC o SPECL
       [`s:C->C`; `t:C->C`; `t':C->C`; `z0:C`; `p EXP 2 - 1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_div c z0 z0 = ring_1 (c:C ring)` SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a:C. field r /\ a IN ring_carrier r /\ ~(a = ring_0 r)
                   ==> ring_div r a a = ring_1 r`,
          FIELD_TAC))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(s:C->C) (ring_1 c) = ring_1 c` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
        MATCH_MP_TAC(ISPECL
         [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
        EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b:C. field r /\ a IN ring_carrier r /\
                     b IN ring_carrier r /\ ~(b = ring_0 r) /\
                     ring_div r a b = ring_1 r
                     ==> a = b`,
          FIELD_TAC))) THEN
        EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(ISPECL
         [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p`] GALOIS_GROUP_IN_CARRIER) THEN
        EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `u:num->K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(act:(C->C)->(num->K)->num->K) fb u IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
      ASSUME_TAC THENL
       [USE_THEN "amem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(act:(C->C)->(num->K)->num->K) t (act fb u) IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
      ASSUME_TAC THENL
       [USE_THEN "amem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "arel" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `(act:(C->C)->(num->K)->num->K) fb u IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`))) THEN
      USE_THEN "fbinv" (fun th ->
        SUBST1_TAC(CONJUNCT1(MATCH_MP th (ASSUME
         `(u:num->K) IN
          group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`)))) THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "fbinv" (fun th -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th (ASSUME
       `(act:(C->C)->(num->K)->num->K) t (act fb u) IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`))));
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "sform" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `sc:(num->K)->num->K`] THEN
      STRIP_TAC THEN
      EXISTS_TAC `(fb:C->C) o (t:C->C) o inverse fb` THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `c:C ring`;
        `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p`;
        `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`;
        `act:(C->C)->(num->K)->num->K`; `fb:C->C`; `t:C->C`]
       GALOIS_GROUP_CONJUGATE_ACTION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "rel") ASSUME_TAC)) THEN
      USE_THEN "tfc" (MP_TAC o SPECL
       [`fb:C->C`; `t:C->C`; `(fb:C->C) o (t:C->C) o inverse fb`; `z0:C`;
        `p EXP 2 - 1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "crule" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "sgf" (MP_TAC o SPECL [`sg:C->C`; `a:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sgd" (MP_TAC o SPECL [`sg:C->C`; `a:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "sform" (MP_TAC o SPEC `sg:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `ab = ring_coset (subring_generated c v) m (a:C)` THEN
    SUBGOAL_THEN `ring_pow c (a:C) p IN v` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ab:C->bool) IN
      ring_carrier(quotient_ring (subring_generated c v) m)`
    ASSUME_TAC THENL
     [EXPAND_TAC "ab" THEN
      USE_THEN "cos" (fun th -> MATCH_MP_TAC(last(CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (quotient_ring (subring_generated c v) m) (ab:C->bool)
        (p EXP 2) = ab`
    ASSUME_TAC THENL
     [USE_THEN "cos" (fun th ->
        MP_TAC(SPECL [`a:C`; `p EXP 2`] (el 3 (CONJUNCTS th)))) THEN
      MLFW_ASM_REWRITE_TAC "cos" [] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (quotient_ring (subring_generated c v) m) (ab:C->bool)
        (ring_pow (quotient_ring (subring_generated c v) m) ab p) =
      ring_of_num (quotient_ring (subring_generated c v) m) n`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_add c (a:C) (ring_pow c a p) IN ring_carrier c /\
        (av:C->real)(ring_add c a (ring_pow c a p)) <= &1`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_add c (a:C) (ring_pow c a p) IN v` MP_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
          PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM]];
        ALL_TAC] THEN
      USE_THEN "resn" (MP_TAC o SPECL
       [`n:num`; `ring_add c (a:C) (ring_pow c a p)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "cos" (fun th ->
        MP_TAC(SPECL [`a:C`; `p:num`] (el 3 (CONJUNCTS th))) THEN
        MP_TAC(SPECL [`a:C`; `ring_pow c (a:C) p`]
          (el 0 (CONJUNCTS th)))) THEN
      MLFW_ASM_REWRITE_TAC "cos" [] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`Fe:((num->K)->num->K)ring`;
      `quotient_ring (subring_generated c v) (m:C->bool)`;
      `io:((num->K)->num->K)->C->bool`; `x:(num->K)->num->K`;
      `ab:C->bool`; `p:num`; `j:num`; `n:num`; `N:num`]
     RING_MONOMORPHISM_FROBENIUS_NORM_TRACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `Fe:((num->K)->num->K)ring`; `W:(num->K)->bool`;
      `(act:(C->C)->(num->K)->num->K) sg`; `x:(num->K)->num->K`;
      `p:num`; `n:num`; `N:num`]
     FREE_MODULE_2_TRACE_OF_LINE_SCALAR) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "sgf" (MP_TAC o SPECL [`sg:C->C`; `a:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sgd" (MP_TAC o SPECL [`sg:C->C`; `a:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_pow c (a:C) (p + 1) IN ring_carrier c /\
      (av:C->real)(ring_pow c a (p + 1)) <= &1`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_pow c (a:C) (p + 1) IN v` MP_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
        PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    USE_THEN "resn" (MP_TAC o SPECL
     [`n:num`; `ring_pow c (a:C) (p + 1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cos" (fun th ->
      MP_TAC(SPECL [`a:C`; `p + 1`] (el 3 (CONJUNCTS th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN CONV_TAC NUMBER_RULE]);;

the_interface := flat_unipotent_type_saved_interface;;
type_invention_error := flat_unipotent_type_saved_tie;;
