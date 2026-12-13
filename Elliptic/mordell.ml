(* ========================================================================= *)
(* Mordell's theorem for elliptic curves over Q with a rational point of     *)
(* order 2, following Silverman and Tate, Chapter III: the abstract descent  *)
(* via heights, the 2-isogeny descent showing that 2 E(Q) has finite index, *)
(* and the reduction of any such curve to y^2 = x^3 + a x^2 + b x with a, b  *)
(* integers by a change of variables.                                        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecqheight.ml";;
needs "Elliptic/ecisog.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mordell_iface = !the_interface;;
let ellport_mordell_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Abstract descent: a height with finite sublevel sets, H(x y) <= c(y)      *)
(* H(x)^2 and H(x)^4 <= d H(x^2) gives finite generation from finiteness     *)
(* of G/2G (Silverman-Tate III.1); and the two index lemmas used to get      *)
(* the finiteness of G/2G from a pair of homomorphisms with psi o phi = 2    *)
(* (Silverman-Tate Lemma 3.9 and its use of the map alpha).                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_DESCENT_ARITH = prove
 (`!b x z:num. z EXP 4 <= b * x EXP 2 /\ b < x ==> z < x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x EXP 4 <= b * x EXP 2` MP_TAC THENL
   [TRANS_TAC LE_TRANS `z EXP 4` THEN ASM_REWRITE_TAC[EXP_MONO_LE];
    REWRITE_TAC[NOT_LE; ARITH_RULE `(4:num) = 2 + 2`; EXP_ADD] THEN
    REWRITE_TAC[LT_MULT_RCANCEL; EXP_EQ_0; EXP_2] THEN
    MP_TAC(SPEC `x:num` LE_SQUARE_REFL) THEN ASM_ARITH_TAC]);;

let ABELIAN_GROUP_DESCENT = prove
 (`!G (h:A->num) s d.
        abelian_group G /\
        (!n. FINITE {x | x IN group_carrier G /\ h x <= n}) /\
        FINITE s /\ s SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?y z. y IN s /\ z IN group_carrier G /\
                       x = group_mul G y (group_mul G z z)) /\
        (!y. y IN group_carrier G
             ==> ?c. !x. x IN group_carrier G
                         ==> h(group_mul G x y) <= c * h(x) EXP 2) /\
        (!x. x IN group_carrier G ==> h(x) EXP 4 <= d * h(group_mul G x x))
        ==> finitely_generated_group G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:A->num` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `IMAGE (\y. (c:A->num)(group_inv G y)) s` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G /\ ~((h:A->num) x <= d * b)
          ==> ?y z. y IN s /\ z IN group_carrier G /\ h z < h x /\
                    x = group_mul G y (group_mul G z z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
      check (is_exists o rand o snd o strip_forall o concl)) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    MAP_EVERY EXISTS_TAC [`y:A`; `z:A`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_DESCENT_ARITH THEN EXISTS_TAC `d * b:num` THEN
    ASM_REWRITE_TAC[GSYM NOT_LE] THEN
    TRANS_TAC LE_TRANS `d * (h:A->num)(group_mul G z z)` THEN
    ASM_SIMP_TAC[GSYM MULT_ASSOC; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    TRANS_TAC LE_TRANS `(c:A->num)(group_inv G y) * h(x:A) EXP 2` THEN
    ASM_SIMP_TAC[LE_MULT_RCANCEL] THEN
    SUBGOAL_THEN `group_mul G z z:A = group_mul G x (group_inv G y)`
    SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_INV]] THEN
    EXPAND_TAC "x" THEN
    SUBGOAL_THEN
     `group_mul G y (group_mul G z z):A = group_mul G (group_mul G z z) y`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[abelian_group; GROUP_MUL];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                   GROUP_MUL_RINV; GROUP_MUL_RID]];
    ALL_TAC] THEN
  REWRITE_TAC[FINITELY_GENERATED_GROUP] THEN
  EXISTS_TAC `s UNION {x | x IN group_carrier G /\ (h:A->num) x <= d * b}` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_SUPERSET; SUBSET] THEN
  SUBGOAL_THEN
   `!n x:A. x IN group_carrier G /\ (h:A->num) x = n
            ==> x IN group_carrier
                 (subgroup_generated G
                   (s UNION {x | x IN group_carrier G /\ h x <= d * b}))`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  ASM_CASES_TAC `(h:A->num) x <= d * b` THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  REPEAT(MATCH_MP_TAC GROUP_MUL_SUBGROUP THEN CONJ_TAC) THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN ASM SET_TAC[];
    ALL_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(h:A->num) z`) THEN ASM_SIMP_TAC[]);;

let ABELIAN_GROUP_INDEX_DOUBLING = prove
 (`!A B (phi:A->B) (psi:B->A) s t.
        abelian_group A /\ group_homomorphism(A,B) phi /\
        group_homomorphism(B,A) psi /\
        (!x. x IN group_carrier A ==> psi(phi x) = group_mul A x x) /\
        FINITE s /\ s SUBSET group_carrier A /\
        (!x. x IN group_carrier A
             ==> ?u v. u IN s /\ v IN group_carrier B /\
                       x = group_mul A u (psi v)) /\
        FINITE t /\ t SUBSET group_carrier B /\
        (!y. y IN group_carrier B
             ==> ?u w. u IN t /\ w IN group_carrier A /\
                       y = group_mul B u (phi w))
        ==> ?r. FINITE r /\ r SUBSET group_carrier A /\
                !x. x IN group_carrier A
                    ==> ?u z. u IN r /\ z IN group_carrier A /\
                              x = group_mul A u (group_mul A z z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  EXISTS_TAC `{group_mul A u ((psi:B->A) v) | u IN s /\ v IN t}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u':B`; `w:A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`group_mul A u ((psi:B->A) u')`; `w:A`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN group_carrier A /\ (psi:B->A) u' IN group_carrier A`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]);;

let FIELD_SQUARE_CLASS_LEMMA = prove
 (`!k a b c e s:K.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        e IN ring_carrier k /\ s IN ring_carrier k /\
        ~(b = ring_0 k) /\ ~(c = ring_0 k) /\ ~(e = ring_0 k) /\
        ~(s = ring_0 k) /\
        (?w. w IN ring_carrier k /\
             ring_mul k a (ring_mul k b c) = ring_pow k w 2) /\
        (?w. w IN ring_carrier k /\ ring_mul k e b = ring_pow k w 2) /\
        (?w. w IN ring_carrier k /\ ring_mul k c s = ring_pow k w 2) /\
        (?w. w IN ring_carrier k /\ ring_mul k e s = ring_pow k w 2)
        ==> ?w. w IN ring_carrier k /\ a = ring_pow k w 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w4:K` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w3:K` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w2:K` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w1:K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [field]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `b:K` th) THEN MP_TAC(SPEC `c:K` th) THEN
    MP_TAC(SPEC `e:K` th) THEN MP_TAC(SPEC `s:K` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ys:K` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ye:K` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `yc:K` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `yb:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_mul k (ring_mul k (ring_mul k w1 w2) (ring_mul k w3 w4))
               (ring_mul k (ring_mul k yb yc) (ring_mul k ye ys)):K` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]);;

let ABELIAN_GROUP_INDEX_SQUARE_CLASSES = prove
 (`!G H (psi:B->A) (alpha:A->K) k S.
        abelian_group G /\ group_homomorphism(H,G) psi /\ field k /\
        (!x. x IN group_carrier G
             ==> alpha x IN ring_carrier k /\ ~(alpha x = ring_0 k)) /\
        alpha(group_id G) = ring_1 k /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> ?w. w IN ring_carrier k /\
                       ring_mul k (alpha(group_mul G x y))
                                  (ring_mul k (alpha x) (alpha y)) =
                       ring_pow k w 2) /\
        (!x. x IN group_carrier G /\
             (?w. w IN ring_carrier k /\ alpha x = ring_pow k w 2)
             ==> ?v. v IN group_carrier H /\ x = psi v) /\
        FINITE S /\ (!s. s IN S ==> s IN ring_carrier k /\ ~(s = ring_0 k)) /\
        (!x. x IN group_carrier G
             ==> ?s w. s IN S /\ w IN ring_carrier k /\
                       ring_mul k (alpha x) s = ring_pow k w 2)
        ==> ?r. FINITE r /\ r SUBSET group_carrier G /\
                !x. x IN group_carrier G
                    ==> ?u v. u IN r /\ v IN group_carrier H /\
                              x = group_mul G u (psi v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `f:A->K` THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; FORALL_AND_THM; TAUT
   `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->K`; `group_carrier G:A->bool`;
                 `IMAGE (f:A->K) (group_carrier G)`]
         FINITE_SUBSET_IMAGE) THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:K->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?u:A. u IN r /\ (f:A->K) u = f x` MP_TAC THENL
   [ASM SET_TAC[]; MATCH_MP_TAC MONO_EXISTS] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?v. v IN group_carrier H /\
        group_mul G (group_inv G u) x = (psi:B->A) v`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC FIELD_SQUARE_CLASS_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`(alpha:A->K)(group_inv G u)`; `(alpha:A->K) x`;
      `(alpha:A->K) u`; `(f:A->K) x`] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `(alpha:A->K) u IN ring_carrier k /\
      alpha (group_inv G u) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `group_inv G u:A`]) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; RING_MUL_LID; RING_MUL];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The 2-descent over any field of characteristic not 2: if alpha has        *)
(* finitely many square classes on C and on Cbar then C/2C is finite.        *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_IN = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        p IN ec_curve(f,a1,a2,a3,a4,a6) <=> ec_curve(f,a1,a2,a3,a4,a6) p`,
  REWRITE_TAC[IN]);;

let EC_ISOG2_DUAL_INDEX = prove
 (`!f (a:A) b S.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        FINITE S /\ (!s. s IN S ==> s IN ring_carrier f /\ ~(s = ring_0 f)) /\
        (!p. ec_curve(f,ring_0 f,a,ring_0 f,b,ring_0 f) p
             ==> ?s w. s IN S /\ w IN ring_carrier f /\
                       ring_mul f (ec_isog2_alpha f (a,b) p) s =
                       ring_pow f w 2)
        ==> ?r. FINITE r /\
                r SUBSET
                group_carrier(ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f)) /\
                !p. p IN
                    group_carrier(ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f))
                    ==> ?u v. u IN r /\
                              v IN group_carrier
                               (ec_group(f,ring_0 f,
                                  ring_neg f (ring_mul f (ring_of_num f 2) a),
                                  ring_0 f,
                                  ring_sub f (ring_pow f a 2)
                                             (ring_mul f (ring_of_num f 4) b),
                                  ring_0 f)) /\
                              p = group_mul
                                   (ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f))
                                   u (ec_isog2_dual f (a,b) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:(A#A)option`,`:A`; `:(A#A)option`,`:B`;
                          `:A`,`:K`] ABELIAN_GROUP_INDEX_SQUARE_CLASSES) THEN
  MAP_EVERY EXISTS_TAC
   [`ec_isog2_alpha f (a:A,b)`; `f:A ring`; `S:A->bool`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 f IN ring_carrier f /\
    ring_neg f (ring_mul f (ring_of_num f 2) a) IN ring_carrier f /\
    ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) IN
    ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ABELIAN_EC_GROUP;
               EC_ISOG2_DUAL_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[EC_GROUP; CONJUNCT1 ec_isog2_alpha; EC_CURVE_IN] THEN
  ASM_SIMP_TAC[EC_ISOG2_ALPHA_NONZERO; EC_ISOG2_ALPHA_MUL] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[ec_curve; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `x:A`; `y:A`]
      EC_ISOG2_DUAL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

let EC_ISOG2_INDEX = prove
 (`!f (a:A) b S.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        FINITE S /\ (!s. s IN S ==> s IN ring_carrier f /\ ~(s = ring_0 f)) /\
        (!p. ec_curve(f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),
                      ring_0 f,
                      ring_sub f (ring_pow f a 2)
                                 (ring_mul f (ring_of_num f 4) b),
                      ring_0 f) p
             ==> ?s w. s IN S /\ w IN ring_carrier f /\
                       ring_mul f
                        (ec_isog2_alpha f
                          (ring_neg f (ring_mul f (ring_of_num f 2) a),
                           ring_sub f (ring_pow f a 2)
                                      (ring_mul f (ring_of_num f 4) b)) p)
                        s =
                       ring_pow f w 2)
        ==> ?r. FINITE r /\
                r SUBSET
                group_carrier
                 (ec_group(f,ring_0 f,
                           ring_neg f (ring_mul f (ring_of_num f 2) a),
                           ring_0 f,
                           ring_sub f (ring_pow f a 2)
                                      (ring_mul f (ring_of_num f 4) b),
                           ring_0 f)) /\
                !p. p IN
                    group_carrier
                     (ec_group(f,ring_0 f,
                               ring_neg f (ring_mul f (ring_of_num f 2) a),
                               ring_0 f,
                               ring_sub f (ring_pow f a 2)
                                          (ring_mul f (ring_of_num f 4) b),
                               ring_0 f))
                    ==> ?u v. u IN r /\
                              v IN group_carrier
                                (ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f)) /\
                              p = group_mul
                                   (ec_group(f,ring_0 f,
                                     ring_neg f
                                      (ring_mul f (ring_of_num f 2) a),
                                     ring_0 f,
                                     ring_sub f (ring_pow f a 2)
                                      (ring_mul f (ring_of_num f 4) b),
                                     ring_0 f))
                                   u (ec_isog2 f (a,b) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:(A#A)option`,`:A`; `:(A#A)option`,`:B`;
                          `:A`,`:K`] ABELIAN_GROUP_INDEX_SQUARE_CLASSES) THEN
  MAP_EVERY EXISTS_TAC
   [`ec_isog2_alpha f
      (ring_neg f (ring_mul f (ring_of_num f 2) a),
       ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b):A)`;
    `f:A ring`; `S:A->bool`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_NONSINGULAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_DUAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_0 f IN ring_carrier f /\
    ring_neg f (ring_mul f (ring_of_num f 2) a) IN ring_carrier f /\
    ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) IN
    ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ABELIAN_EC_GROUP;
               EC_ISOG2_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[EC_GROUP; CONJUNCT1 ec_isog2_alpha; EC_CURVE_IN] THEN
  ASM_SIMP_TAC[EC_ISOG2_ALPHA_NONZERO; EC_ISOG2_ALPHA_MUL] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[ec_curve; ec_isog2];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `x:A`; `y:A`]
      EC_ISOG2_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

let EC_ISOG2_WEAK_MORDELL_WEIL = prove
 (`!f (a:A) b S U.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        FINITE S /\ (!s. s IN S ==> s IN ring_carrier f /\ ~(s = ring_0 f)) /\
        (!p. ec_curve(f,ring_0 f,a,ring_0 f,b,ring_0 f) p
             ==> ?s w. s IN S /\ w IN ring_carrier f /\
                       ring_mul f (ec_isog2_alpha f (a,b) p) s =
                       ring_pow f w 2) /\
        FINITE U /\ (!s. s IN U ==> s IN ring_carrier f /\ ~(s = ring_0 f)) /\
        (!p. ec_curve(f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),
                      ring_0 f,
                      ring_sub f (ring_pow f a 2)
                                 (ring_mul f (ring_of_num f 4) b),
                      ring_0 f) p
             ==> ?s w. s IN U /\ w IN ring_carrier f /\
                       ring_mul f
                        (ec_isog2_alpha f
                          (ring_neg f (ring_mul f (ring_of_num f 2) a),
                           ring_sub f (ring_pow f a 2)
                                      (ring_mul f (ring_of_num f 4) b)) p)
                        s =
                       ring_pow f w 2)
        ==> ?r. FINITE r /\
                r SUBSET
                group_carrier(ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f)) /\
                !p. p IN
                    group_carrier(ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f))
                    ==> ?u v. u IN r /\
                              v IN group_carrier
                                (ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f)) /\
                              p = group_mul
                                   (ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f))
                                   u
                                   (group_mul
                                     (ec_group(f,ring_0 f,a,ring_0 f,b,
                                               ring_0 f)) v v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `S:A->bool`]
    EC_ISOG2_DUAL_INDEX) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `U:A->bool`] EC_ISOG2_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A#A)option->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(A#A)option->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(INST_TYPE [`:(A#A)option`,`:A`; `:(A#A)option`,`:B`]
    ABELIAN_GROUP_INDEX_DOUBLING) THEN
  MAP_EVERY EXISTS_TAC
   [`ec_group(f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),
              ring_0 f,
              ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
              ring_0 (f:A ring))`;
    `ec_isog2 f (a:A,b)`; `ec_isog2_dual f (a:A,b)`;
    `s:(A#A)option->bool`; `t:(A#A)option->bool`] THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_ISOG2_HOMOMORPHISM;
               EC_ISOG2_DUAL_HOMOMORPHISM; RING_0] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; RING_0] THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0; EC_CURVE_IN; EC_ISOG2_DUAL_ISOG2]);;

(* ------------------------------------------------------------------------- *)
(* Over Q: x(P) times a suitable divisor of b is a square, so alpha has      *)
(* finite image modulo squares.                                              *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_COPRIME_FRAC = prove
 (`!x. rational x
       ==> ?p q. coprime(p,q) /\ ~(q = &0) /\
                 x = real_of_int p / real_of_int q`,
  MESON_TAC[RAT_HEIGHT_LOWEST_TERMS; INT_LT_REFL]);;

let RATIONAL_ISOG2_ALPHA_LEMMA = prove
 (`!a b:int x y.
        rational x /\ rational y /\ ~(x = &0) /\
        y pow 2 = x pow 3 + real_of_int a * x pow 2 + real_of_int b * x
        ==> ?d w. d divides b /\ ~(d = &0) /\ rational w /\
                  x * real_of_int d = w pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `y:real` RATIONAL_COPRIME_FRAC) THEN
  MP_TAC(SPEC `x:real` RATIONAL_COPRIME_FRAC) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `s:int`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(p:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(real_of_int p / real_of_int q = &0)` THEN
    ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:int) pow 2 * ((p:int) * q * (p pow 2 + a * p * q + b * q pow 2)) =
    ((r:int) * q pow 2) pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_add_th] THEN
    MAP_EVERY UNDISCH_TAC [`~(q:int = &0)`; `~(s:int = &0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:int`; `(p:int) * q * (p pow 2 + a * p * q + b * q pow 2)`;
                 `(r:int) * q pow 2`; `2:num`] INT_POW_MUL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  SUBGOAL_THEN `~(gcd(p:int,p pow 2 + a * p * q + b * q pow 2) = &0)`
  MP_TAC THENL [ASM_REWRITE_TAC[INT_GCD_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:int`; `(p:int) pow 2 + a * p * q + b * q pow 2`]
    INT_GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(p:int,p pow 2 + a * p * q + b * q pow 2)`,`g:int`) THEN
  GEN_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `k1:int`] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) `p:int` o lhs o concl)) THEN
  MP_TAC(ISPECL [`g:int`; `((p1:int) * q) * k1`; `t:int`; `2:num`]
    INT_POW_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p1 * g) * q * ((p1 * g) pow 2 + a * (p1 * g) * q +
                 b * q pow 2) = (t:int) pow 2` THEN
    UNDISCH_TAC `(p1 * g) pow 2 + a * (p1 * g) * q + b * q pow 2 =
                 (k1:int) * g` THEN
    CONV_TAC INT_RING;
    DISCH_THEN(X_CHOOSE_TAC `t1:int`)] THEN
  SUBGOAL_THEN `coprime((p1:int) * q,k1)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(p1 * g:int,q)`; `coprime(p1:int,k1)`;
      `(p1 * g) pow 2 + a * (p1 * g) * q + b * q pow 2 = (k1:int) * g`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:int) divides b` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(p1 * g:int,q)`;
      `(p1 * g) pow 2 + a * (p1 * g) * q + b * q pow 2 = (k1:int) * g`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`2:num`; `(p1:int) * q`; `k1:int`; `t1:int`]
    INT_COPRIME_POW_ABS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (INT_ARITH `!x y:int. abs x = y ==> x = y \/ x = --y`) o CONJUNCT1) THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [EXISTS_TAC `g:int`; EXISTS_TAC `--g:int`] THEN
  EXISTS_TAC `real_of_int u * real_of_int g / real_of_int q` THEN
  ASM_REWRITE_TAC[INT_DIVIDES_LNEG; INT_NEG_EQ_0] THEN
  SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `(p1:int) * q` o lhs o concl)) THEN
  UNDISCH_TAC `~(q:int = &0)` THEN
  REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_neg_th; int_of_num_th] THEN
  CONV_TAC REAL_FIELD);;

let RATIONAL_ISOG2_ALPHA_CLASSES = prove
 (`!a b:int p.
        ~(b = &0) /\
        ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,&0) p
        ==> ?d w. d divides b /\ ~(d = &0) /\ rational w /\
                  ec_isog2_alpha rational_field
                    (real_of_int a,real_of_int b) p *
                  real_of_int d = w pow 2`,
  REPLICATE_TAC 2 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              ec_curve] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&1:int`; `&1`] THEN
    REWRITE_TAC[INT_DIVIDES_1; RATIONAL_NUM; int_of_num_th] THEN
    CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [MAP_EVERY EXISTS_TAC [`b:int`; `real_of_int b`] THEN
      ASM_REWRITE_TAC[INT_DIVIDES_REFL; RATIONAL_REAL_OF_INT] THEN
      CONV_TAC REAL_RING;
      MP_TAC(SPECL [`a:int`; `b:int`; `x:real`; `y:real`]
        RATIONAL_ISOG2_ALPHA_LEMMA) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      CONV_TAC REAL_RING]]);;

let FINITE_INT_DIVISORS = prove
 (`!n:int. ~(n = &0) ==> FINITE {d | d divides n /\ ~(d = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{d:int | --(abs n) <= d /\ d <= abs n}` THEN
  REWRITE_TAC[FINITE_INT_SEG; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `d:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  ASM_INT_ARITH_TAC);;

let RATIONAL_ISOG2_WEAK_MORDELL_WEIL = prove
 (`!a b:int.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
        ==> ?r. FINITE r /\
                r SUBSET group_carrier
                  (ec_group(rational_field,&0,real_of_int a,&0,
                            real_of_int b,&0)) /\
                !p. p IN group_carrier
                      (ec_group(rational_field,&0,real_of_int a,&0,
                                real_of_int b,&0))
                    ==> ?u v. u IN r /\
                              v IN group_carrier
                                (ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)) /\
                              p = group_mul
                                   (ec_group(rational_field,&0,real_of_int a,
                                             &0,real_of_int b,&0))
                                   u
                                   (group_mul
                                    (ec_group(rational_field,&0,real_of_int a,
                                              &0,real_of_int b,&0))
                                    v v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rational_field`; `real_of_int a`; `real_of_int b`;
    `IMAGE real_of_int {d | d divides b /\ ~(d = &0)}`;
    `IMAGE real_of_int {d | d divides (a pow 2 - &4 * b) /\ ~(d = &0)}`]
   EC_ISOG2_WEAK_MORDELL_WEIL) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM RATIONAL_FIELD_CLAUSES; FIELD_RATIONAL_FIELD] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD] THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT; GSYM int_of_num_th; GSYM int_eq;
              GSYM int_mul_th; GSYM int_pow_th; GSYM int_sub_th;
              GSYM int_neg_th] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INT_DIVISORS; FORALL_IN_IMAGE;
               IN_ELIM_THM; EXISTS_IN_IMAGE; RATIONAL_REAL_OF_INT] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[int_of_num_th] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN MESON_TAC[];
    X_GEN_TAC `p:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `p:(real#real)option`]
      RATIONAL_ISOG2_ALPHA_CLASSES) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN MESON_TAC[];
    X_GEN_TAC `p:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--(&2 * a):int`; `a pow 2 - &4 * b:int`;
                  `p:(real#real)option`] RATIONAL_ISOG2_ALPHA_CLASSES) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Weak Mordell-Weil implies Mordell-Weil for an integral model.             *)
(* ------------------------------------------------------------------------- *)

let EC_RATIONAL_DESCENT = prove
 (`!a1 a2 a3 a4 a6:int s.
        ~(ec_disc(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                  real_of_int a4,real_of_int a6) = &0) /\
        FINITE s /\
        s SUBSET group_carrier(ec_group(rational_field,real_of_int a1,
                                        real_of_int a2,real_of_int a3,
                                        real_of_int a4,real_of_int a6)) /\
        (!p. p IN group_carrier(ec_group(rational_field,real_of_int a1,
                                         real_of_int a2,real_of_int a3,
                                         real_of_int a4,real_of_int a6))
             ==> ?u v. u IN s /\
                       v IN group_carrier(ec_group(rational_field,
                                real_of_int a1,real_of_int a2,real_of_int a3,
                                real_of_int a4,real_of_int a6)) /\
                       p = group_mul(ec_group(rational_field,real_of_int a1,
                                real_of_int a2,real_of_int a3,real_of_int a4,
                                real_of_int a6)) u
                           (group_mul(ec_group(rational_field,real_of_int a1,
                                real_of_int a2,real_of_int a3,real_of_int a4,
                                real_of_int a6)) v v))
        ==> finitely_generated_group
             (ec_group(rational_field,real_of_int a1,real_of_int a2,
                       real_of_int a3,real_of_int a4,real_of_int a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_TAC `d:num`
   (UNDISCH(SPECL [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`]
     EC_QHEIGHT_DOUBLE)) THEN
  MP_TAC(SPECL [`real_of_int a1`; `real_of_int a2`; `real_of_int a3`;
                `real_of_int a4`; `real_of_int a6`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
    MATCH_MP_TAC ABELIAN_GROUP_DESCENT THEN
    MAP_EVERY EXISTS_TAC [`ec_qheight`; `s:(real#real)option->bool`;
                          `d + 1`] THEN
    REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EC_QHEIGHT_FINITE THEN
    REWRITE_TAC[RATIONAL_REAL_OF_INT];
    REWRITE_TAC[EC_QHEIGHT_ADD];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[ec_add; ec_qheight] THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p1:real`; `p2:real`]) THEN
    ASM_REWRITE_TAC[ec_qheight] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Mordell's theorem for y^2 = x^3 + a x^2 + b x with a, b integers, and     *)
(* for any curve over Q with a rational point of order 2.                    *)
(* ------------------------------------------------------------------------- *)

let MORDELL_WEIL_ISOG2 = prove
 (`!a b:int.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
        ==> finitely_generated_group
             (ec_group(rational_field,&0,real_of_int a,&0,real_of_int b,&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0:int`; `a:int`; `&0:int`; `b:int`; `&0:int`]
    EC_RATIONAL_DESCENT) THEN
  REWRITE_TAC[int_of_num_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] RATIONAL_ISOG2_WEAK_MORDELL_WEIL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `r:(real#real)option->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a`; `real_of_int b`]
    EC_ISOG2_NONSINGULAR) THEN
  REWRITE_TAC[ec_nonsingular; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REWRITE_TAC[GSYM RATIONAL_FIELD_CLAUSES; FIELD_RATIONAL_FIELD] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
              RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq; GSYM int_mul_th;
              GSYM int_pow_th; GSYM int_sub_th] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[int_of_num_th]);;

let RATIONAL_COMMON_DENOMINATOR = prove
 (`!a b. rational a /\ rational b
         ==> ?d m n. ~(d = &0) /\
                     a * real_of_int d pow 2 = real_of_int m /\
                     b * real_of_int d pow 4 = real_of_int n`,
  REWRITE_TAC[RATIONAL_INT_FRAC] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(q:int) * q'`; `(p:int) * q * q' pow 2`;
    `(p':int) * q pow 4 * q' pow 3`] THEN
  ASM_REWRITE_TAC[INT_ENTIRE; int_mul_th; int_pow_th] THEN
  SUBGOAL_THEN `~(real_of_int q = &0) /\ ~(real_of_int q' = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; CONV_TAC REAL_FIELD]);;

let EC_DISC_ISOG2_FORM = prove
 (`!a b. ec_disc(rational_field,&0,a,&0,b,&0) =
         &16 * b pow 2 * (a pow 2 - &4 * b)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

let MORDELL_WEIL_TWO_TORSION = prove
 (`!a1 a2 a3 a4 a6 x0 y0.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_neg(rational_field,a1,a2,a3,a4,a6) (SOME(x0,y0)) = SOME(x0,y0)
        ==> finitely_generated_group(ec_group(rational_field,a1,a2,a3,a4,a6))`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATIONAL_EC_CURVE) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `x0:real`; `y0:real`]
    EC_COV_TWO_TORSION) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `ring_1 rational_field`; `x0:real`;
                 `ring_neg rational_field
                   (ring_div rational_field a1
                     (ring_of_num rational_field 2))`; `y0:real`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `ring_1 rational_field`; `x0:real`;
                 `ring_neg rational_field
                   (ring_div rational_field a1
                     (ring_of_num rational_field 2))`; `y0:real`]
    EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
SUBGOAL_THEN
   `ring_1 rational_field IN ring_carrier rational_field /\
    ring_neg rational_field
     (ring_div rational_field a1 (ring_of_num rational_field 2)) IN
    ring_carrier rational_field /\
    ~(ring_1 rational_field = ring_0 rational_field)`
  (fun th -> REWRITE_TAC[th] THEN
             REWRITE_TAC[REWRITE_RULE[IN_RATIONAL_FIELD] th]) THENL
   [REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_NUM] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED; REAL_POW_ONE; REAL_DIV_1] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
MP_TAC(SPECL [`a:real`; `b:real`] RATIONAL_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `m:int`; `n:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`; `&0`;
                 `inv(real_of_int d)`] EC_COV_SCALE) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`; `&0`;
                 `inv(real_of_int d)`; `&0`; `&0`; `&0`]
    EC_COV_INVARIANTS) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`; `&0`;
                 `inv(real_of_int d)`; `&0`; `&0`; `&0`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
              RATIONAL_NUM; REAL_INV_EQ_0] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[real_div; REAL_POW_INV; REAL_INV_INV; REAL_MUL_LZERO] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
MP_TAC(SPECL [`m:int`; `n:int`] MORDELL_WEIL_ISOG2) THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `~(ec_disc(rational_field,&0,real_of_int m,&0,real_of_int n,&0) = &0)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; ARITH_EQ]; ALL_TAC] THEN
    REWRITE_TAC[EC_DISC_ISOG2_FORM] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
                GSYM int_sub_th; GSYM int_eq] THEN
    REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; DE_MORGAN_THM] THEN
    REWRITE_TAC[ARITH_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[];
    ASM_SMT_TAC[ISOMORPHIC_GROUP_FINITE_GENERATION;
                  ISOMORPHIC_GROUP_TRANS]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mordell_iface;;
type_invention_error := ellport_mordell_tie;;
