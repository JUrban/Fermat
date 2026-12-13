(* ========================================================================= *)
(* The pullback of differentials along a map of function fields: orders in   *)
(* the tame case, the Riemann-Hurwitz formula from the degrees of canonical  *)
(* divisors, linearity, composition, regular differentials, and the regular, *)
(* simple-pole and residue conditions under pullback.                        *)
(*                                                                           *)
(* For j : l -> l' and om = g dt (t the uniformizer of the place v below w), *)
(* the pullback is j(g) d(j t) (KAHLER_PULLBACK_SMUL_D, and                  *)
(* KAHLER_PULLBACK_SMUL_D_GEN for any square j(h c) = h'(c)); for a          *)
(* derivation D of l' with D s = 1 (s the uniformizer of w) whose values at  *)
(* units are integral, j t = u s^e gives D(j t) = s^(e-1) (e u + s D u) of   *)
(* order e - 1 when e is nonzero (CURVE_TAME_DERIVATION_ORD). Over a perfect *)
(* k, D is d/ds (CURVE_UNIFORMIZER_DERIVATION); on a curve where             *)
(* d(uniformizer) spans Omega at every place it is the coefficient on ds     *)
(* (CURVE_KAHLER_COEFF_IS_DERIVATION), integral at units by hypothesis.      *)
(* Hence ord_w(pullback) = e ord_v(om) + e - 1                               *)
(* (CURVE_ORD_PULLBACK_DIFF_TAME, CURVE_ORD_DIFFERENTIAL_MAP_TAME) and the   *)
(* pullback of a nonzero differential is nonzero.                            *)
(*                                                                           *)
(* The divisors c, c' of om0 and of its pullback differ by the ramification  *)
(* divisor, c' - pullback(c) = sum of (e_w - 1) w                            *)
(* (CURVE_RAMIFICATION_DIVISOR_TAME): it is finite, so almost every place is *)
(* unramified, and taking degrees (the pullback multiplies them by n, the    *)
(* fundamental identity) gives Riemann-Hurwitz. Regular differentials pull   *)
(* back to regular ones (CURVE_PULLBACK_DIFF_REGULAR_GEN: the coefficient of *)
(* d(j t) on ds is integral), and so do the simple-pole and residue          *)
(* conditions, the residue multiplied by e (CURVE_PULLBACK_DIFF_POLAR_GEN,   *)
(* with the logarithmic derivative).                                         *)
(*                                                                           *)
(* The places of l' are over k via j o h; the pullback is kahler_lift of z   *)
(* |-> d(j z) into Omega(l'/k) as an l-module through j (along s into        *)
(* Omega(l/k)). Some hypotheses are kept where the proofs do not need them.  *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 29 theorems of this file are kept.  *)

needs "FLT/curvebcfibre.ml";;
needs "FLT/curveweil.ml";;

(* ------------------------------------------------------------------------- *)
(* The pullback of g dt; orders of derivatives in the tame case              *)
(* ------------------------------------------------------------------------- *)

(* The pullback of g dt is j(g) d(j t)                                       *)
let KAHLER_PULLBACK_SMUL_D = prove
 (`!k l l' (h:A->B) (j:B->C) g t.
        field_extension (k,l) h /\ ring_homomorphism (l,l') j /\
        g IN ring_carrier l /\ t IN ring_carrier l
        ==> kahler_lift (k,l) h
             (FST(kahler_module (k,l') (j o h)),
              \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
             (\z. kahler_d (k,l') (j o h) (j z))
             (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) =
            SND(kahler_module (k,l') (j o h)) (j g)
             (kahler_d (k,l') (j o h) (j t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l':C ring`; `h:A->B`;
                 `(j:B->C) o (h:A->B)`; `I:A->A`; `j:B->C`]
    KAHLER_BASE_CHANGE_MAP_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; o_THM; I_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]);;

(* A unit plus an element of the maximal ideal is a unit                     *)
let CURVE_ORD_ADD_UNIT = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\ curve_ord l w x = &0 /\
        y IN ring_carrier l /\ (y = ring_0 l \/ &0 < curve_ord l w y)
        ==> ~(ring_add l x y = ring_0 l) /\
            curve_ord l w (ring_add l x y) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < curve_ord l w (y:B)` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
    CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC `&0 < curve_ord l w (ring_neg l (x:B))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[INT_LT_REFL]);;

(* A ring identity for the derivative of u s^(n + 1)                         *)
let CURVE_TAME_DERIVATION_STEP = prove
 (`!r u c p s d:A.
        u IN ring_carrier r /\ c IN ring_carrier r /\ p IN ring_carrier r /\
        s IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_add r (ring_mul r u (ring_mul r c p))
                       (ring_mul r (ring_mul r s p) d) =
            ring_mul r p (ring_add r (ring_mul r c u) (ring_mul r s d))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* For a derivation D with D s = 1 (s of order 1) whose values at units are  *)
(* integral, an f of order n + 1 with n + 1 nonzero in l has D f nonzero, of *)
(* order n                                                                   *)
let CURVE_TAME_DERIVATION_ORD = prove
 (`!k l (h:A->B) w s D f n.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        s IN ring_carrier l /\ curve_ord l w s = &1 /\
        derivation (k,l) h (ring_module l) D /\ D s = ring_1 l /\
        (!u. u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l w u = &0
             ==> D u = ring_0 l \/ &0 <= curve_ord l w (D u)) /\
        f IN ring_carrier l /\ curve_ord l w f = &(SUC n) /\
        ~(ring_of_num l (SUC n) = ring_0 l)
        ==> ~(D f = ring_0 l) /\ curve_ord l w (D f) = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(f:B = ring_0 l) /\ ~(s:B = ring_0 l)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `curve_ord l w (f:B) = &(SUC n)`;
      UNDISCH_TAC `curve_ord l w (s:B) = &1`] THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_OF_NUM_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_pow l s (SUC n)) =
    ring_mul l (ring_of_num l (SUC n)) (ring_pow l s n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`; `s:B`;
                   `n:num`] DERIVATION_RING_MODULE_POW) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_POW];
    ALL_TAC] THEN
  UNDISCH_TAC `derivation (k,l) (h:A->B) (ring_module l) (D:B->B)` THEN
  REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `s:B`; `f:B`]
    CURVE_ORD_UNIT_MUL_POW) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (s:B) n IN ring_carrier l /\ ~(ring_pow l s n = ring_0 l) /\
    ring_pow l (s:B) (SUC n) IN ring_carrier l /\
    ~(ring_pow l s (SUC n) = ring_0 l) /\
    ring_of_num l (SUC n) IN ring_carrier l /\
    (D:B->B) u IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (u:B) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                   `ring_pow l (s:B) (SUC n)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `s:B`;
                   `SUC n`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->B) u = ring_0 l \/ &0 <= curve_ord l w (D u)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B) (ring_mul l u (ring_pow l s (SUC n))) =
    ring_mul l (ring_pow l s n)
     (ring_add l (ring_mul l (ring_of_num l (SUC n)) u)
                 (ring_mul l s (D u)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC CURVE_TAME_DERIVATION_STEP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_of_num (l:B ring) (SUC n)`; `u:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `SUC n`]
    CURVE_ORD_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_mul l (ring_of_num l (SUC n)) (u:B)`;
                 `ring_mul l (s:B) (D(u:B))`] CURVE_ORD_ADD_UNIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
    ASM_CASES_TAC `(D:B->B) u = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `s:B`; `(D:B->B) u`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(D:B->B) u = ring_0 l \/ &0 <= curve_ord l w (D u)` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_ADD; RING_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (s:B) n`;
                 `ring_add l (ring_mul l (ring_of_num l (SUC n)) u)
                             (ring_mul l (s:B) (D(u:B)))`] CURVE_ORD_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `s:B`;
                 `n:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Coefficients on ds on a curve; the order of the pullback                  *)
(* ------------------------------------------------------------------------- *)

(* On a curve the coefficient on a nonzero ds is additive and l-linear       *)
let CURVE_KAHLER_COEFF_LINEAR = prove
 (`!k l (h:A->B) s.
        field_extension (k,l) h /\ curve_over (k,l) h /\ s IN ring_carrier l /\
        ~(kahler_d (k,l) h s = group_id(FST(kahler_module (k,l) h)))
        ==> (!om om'. om IN group_carrier(FST(kahler_module (k,l) h)) /\
                      om' IN group_carrier(FST(kahler_module (k,l) h))
                      ==> curve_kahler_coeff (k,l) h s
                           (group_mul (FST(kahler_module (k,l) h)) om om') =
                          ring_add l (curve_kahler_coeff (k,l) h s om)
                                     (curve_kahler_coeff (k,l) h s om')) /\
            (!a om. a IN ring_carrier l /\
                    om IN group_carrier(FST(kahler_module (k,l) h))
                    ==> curve_kahler_coeff (k,l) h s
                         (SND(kahler_module (k,l) h) a om) =
                        ring_mul l a (curve_kahler_coeff (k,l) h s om)) /\
            curve_kahler_coeff (k,l) h s
             (group_id(FST(kahler_module (k,l) h))) = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) s IN group_carrier(FST(kahler_module (k,l) h))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`om:(B->B)->bool`; `om':(B->B)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (FST(kahler_module (k,l) (h:A->B))) om om' =
      SND(kahler_module (k,l) h)
       (ring_add l (curve_kahler_coeff (k,l) h s om)
                   (curve_kahler_coeff (k,l) h s om'))
       (kahler_d (k,l) h s)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[KAHLER_MODULE_ADD_SMUL; CURVE_KAHLER_COEFF_IN_CARRIER;
                   CURVE_KAHLER_COEFF_CURVE];
      ASM_SIMP_TAC[CURVE_KAHLER_COEFF_SMUL_D_GEN; RING_ADD;
                   CURVE_KAHLER_COEFF_IN_CARRIER]];
    MAP_EVERY X_GEN_TAC [`a:B`; `om:(B->B)->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `SND(kahler_module (k,l) (h:A->B)) a om =
      SND(kahler_module (k,l) h)
       (ring_mul l a (curve_kahler_coeff (k,l) h s om))
       (kahler_d (k,l) h s)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[KAHLER_MODULE_MUL_SMUL; CURVE_KAHLER_COEFF_IN_CARRIER;
                   CURVE_KAHLER_COEFF_CURVE];
      ASM_SIMP_TAC[CURVE_KAHLER_COEFF_SMUL_D_GEN; RING_MUL;
                   CURVE_KAHLER_COEFF_IN_CARRIER]];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B`; `ring_0 l:B`]
      CURVE_KAHLER_COEFF_SMUL_D_GEN) THEN
    ASM_SIMP_TAC[RING_0; KAHLER_MODULE_SMUL_0]]);;

(* On a curve, f |-> the coefficient of df on a nonzero ds is a derivation   *)
(* with value 1 at s                                                         *)
let CURVE_KAHLER_COEFF_IS_DERIVATION = prove
 (`!k l (h:A->B) s.
        field_extension (k,l) h /\ curve_over (k,l) h /\ s IN ring_carrier l /\
        ~(kahler_d (k,l) h s = group_id(FST(kahler_module (k,l) h)))
        ==> derivation (k,l) h (ring_module l)
             (\f. curve_kahler_coeff (k,l) h s (kahler_d (k,l) h f)) /\
            curve_kahler_coeff (k,l) h s (kahler_d (k,l) h s) = ring_1 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B`]
    CURVE_KAHLER_COEFF_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_KAHLER_COEFF_IN_CARRIER; KAHLER_MODULE_SMUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B`; `ring_1 l:B`]
    CURVE_KAHLER_COEFF_SMUL_D_GEN) THEN
  ASM_SIMP_TAC[RING_1; KAHLER_MODULE_SMUL_1; RING_MUL_LID;
               CURVE_KAHLER_COEFF_IN_CARRIER]);;

(* If dt spans Omega(l/k) and Omega(l/k) is nonzero then dt is nonzero       *)
let KAHLER_SPAN_D_NONZERO = prove
 (`!k l (h:A->B) t om.
        module_span l (kahler_module (k,l) h) {kahler_d (k,l) h t} =
        group_carrier(FST(kahler_module (k,l) h)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h)))
        ==> ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h)))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~(om = group_id(FST(kahler_module (k,l) (h:A->B))))` THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `om IN group_carrier(FST(kahler_module (k,l) (h:A->B)))` THEN
  UNDISCH_TAC
   `module_span l (kahler_module (k,l) (h:A->B)) {kahler_d (k,l) h t} =
    group_carrier(FST(kahler_module (k,l) h))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`l:B ring`; `kahler_module (k,l) (h:A->B)`;
                 `{group_id(FST(kahler_module (k,l) (h:A->B)))}`]
    MODULE_SPAN_EQ_SELF) THEN
  REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                 `SND(kahler_module (k,l) (h:A->B))`] SUBMODULE_TRIVIAL) THEN
  REWRITE_TAC[KAHLER_MODULE_PAIR; MODULE_KAHLER_MODULE; PAIR] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_SING]);;

(* The pullback of g dt (g nonzero) is nonzero and its coefficient on ds     *)
(* has order e ord_v g + e - 1, given e nonzero in l' and a derivation D     *)
(* of l' with D s = 1, df = (D f) ds and integral values at units            *)
let CURVE_PULLBACK_DIFF_TAME_CORE = prove
 (`!k l l' (h:A->B) (j:B->C) v w t s D g.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\
        s IN ring_carrier l' /\ curve_ord l' w s = &1 /\
        ~(kahler_d (k,l') (j o h) s =
          group_id(FST(kahler_module (k,l') (j o h)))) /\
        derivation (k,l') (j o h) (ring_module l') D /\ D s = ring_1 l' /\
        (!f. f IN ring_carrier l'
             ==> SND(kahler_module (k,l') (j o h)) (D f)
                  (kahler_d (k,l') (j o h) s) =
                 kahler_d (k,l') (j o h) f) /\
        (!u. u IN ring_carrier l' /\ ~(u = ring_0 l') /\
             curve_ord l' w u = &0
             ==> D u = ring_0 l' \/ &0 <= curve_ord l' w (D u)) /\
        ~(ring_of_num l'
           (ramification_index
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
          ring_0 l') /\
        g IN ring_carrier l /\ ~(g = ring_0 l)
        ==> ~(kahler_lift (k,l) h
               (FST(kahler_module (k,l') (j o h)),
                \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
               (\z. kahler_d (k,l') (j o h) (j z))
               (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) =
              group_id(FST(kahler_module (k,l') (j o h)))) /\
            curve_ord l' w
             (curve_kahler_coeff (k,l') (j o h) s
               (kahler_lift (k,l) h
                 (FST(kahler_module (k,l') (j o h)),
                  \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
                 (\z. kahler_d (k,l') (j o h) (j z))
                 (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)))) =
            &(ramification_index
               (subring_generated l v,subring_generated l' w) j
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l v g +
            (&(ramification_index
                (subring_generated l v,subring_generated l' w) j
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) -
             &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> rand(concl th) = `w:C->bool`)) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l') (j:B->C) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) t IN ring_carrier l' /\ j g IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((j:B->C) g = ring_0 l')` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `g:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:C->C)((j:B->C) t) IN ring_carrier l'` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated (l:B ring) v,subring_generated (l':C ring) w)
         (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `t:B`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `g:B`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. e = SUC n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `e - 1` THEN UNDISCH_TAC `0 < e` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `w:C->bool`; `s:C`; `D:C->C`; `(j:B->C) t`; `n:num`]
    CURVE_TAME_DERIVATION_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `kahler_lift (k,l) (h:A->B)
     (FST(kahler_module (k,l') ((j:B->C) o h)),
      \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
     (\z. kahler_d (k,l') (j o h) (j z))
     (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) =
    SND(kahler_module (k,l') (j o h))
     (ring_mul l' (j g) ((D:C->C)(j t)))
     (kahler_d (k,l') (j o h) s)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                   `j:B->C`; `g:B`; `t:B`] KAHLER_PULLBACK_SMUL_D) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[KAHLER_MODULE_MUL_SMUL; KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l' ((j:B->C) g) ((D:C->C)(j t)) IN ring_carrier l' /\
    ~(ring_mul l' (j g) (D(j t)) = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `s:C`;
                 `ring_mul l' ((j:B->C) g) ((D:C->C)(j t))`]
    CURVE_KAHLER_COEFF_SMUL_D_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`l':C ring`;
                   `FST(kahler_module (k,l') ((j:B->C) o (h:A->B)))`;
                   `SND(kahler_module (k,l') ((j:B->C) o (h:A->B)))`;
                   `ring_mul l' ((j:B->C) g) ((D:C->C)(j t))`;
                   `kahler_d (k,l') ((j:B->C) o (h:A->B)) s`]
      FIELD_MODULE_SMUL_EQ_ID) THEN
    ASM_SIMP_TAC[KAHLER_MODULE_PAIR; KAHLER_D_IN_CARRIER];
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(j:B->C) g`; `(D:C->C)((j:B->C) t)`]
      CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Orders of pulled-back differentials in the tame case                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_PULLBACK_DIFF_TAME = prove
 (`!k l l' (h:A->B) (j:B->C) x0 x w om.
        perfect_field k /\ field_extension (k,l) h /\
        field_extension (k,l') (j o h) /\
        x0 IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l
           (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
        x IN ring_carrier l' /\
        finite_extension
         (subfield_generated l'
           (x INSERT IMAGE (j o h) (ring_carrier k)),l') I /\
        algebraic_extension (l,l') j /\
        curve_place (k,l') (j o h) w /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h))) /\
        ~(ring_of_num k
           (ramification_index
             (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
              subring_generated l' w) j
             {y | y IN w /\
                  (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
          ring_0 k)
        ==> curve_ord l' w
             (curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
               (kahler_lift (k,l) h
                 (FST(kahler_module (k,l') (j o h)),
                  \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
                 (\z. kahler_d (k,l') (j o h) (j z)) om)) =
            &(ramification_index
               (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                subring_generated l' w) j
               {y | y IN w /\
                    (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l {y | y IN ring_carrier l /\ j y IN w}
             (curve_kahler_coeff (k,l) h
              (curve_uniformizer l {y | y IN ring_carrier l /\ j y IN w})
               om) +
            (&(ramification_index
                (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                 subring_generated l' w) j
                {y | y IN w /\
                     (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated (l:B ring) v,subring_generated (l':C ring) w)
         (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  THEN
  ABBREV_TAC `t = curve_uniformizer (l:B ring) v` THEN
  ABBREV_TAC `s = curve_uniformizer (l':C ring) w` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension
     (subfield_generated l'
       (x INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k)),l') I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `x:C`;
                 `w:C->bool`; `s:C`] CURVE_KAHLER_D_UNIFORMIZER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `x:C`;
                 `w:C->bool`; `s:C`] CURVE_UNIFORMIZER_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier l'
        ==> SND(kahler_module (k,l') ((j:B->C) o (h:A->B))) ((D:C->C) f)
             (kahler_d (k,l') (j o h) s) =
            kahler_d (k,l') (j o h) f`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `x:C`;
                   `w:C->bool`; `s:C`;
                   `kahler_d (k,l') ((j:B->C) o (h:A->B)) f`]
      CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier l' /\ ~(u = ring_0 l') /\ curve_ord l' w u = &0
        ==> (D:C->C) u = ring_0 l' \/ &0 <= curve_ord l' w (D u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:C` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(D:C->C) u = ring_0 l'` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:C) IN w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `u:C`] CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(D:C->C) u IN ring_carrier l'` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
      REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(D:C->C) u`] CURVE_PLACE_MEM_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (l':C ring) e = ring_0 l')` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_monomorphism (k,l') ((j:B->C) o (h:A->B))`
    ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `ring_of_num (k:A ring) e`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `g = curve_kahler_coeff (k,l) (h:A->B) t om` THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(om = group_id(FST(kahler_module (k,l) (h:A->B))))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x0:B`; `v:B->bool`;
                   `t:B`; `om:(B->B)->bool`]
      CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0; KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x0:B`; `v:B->bool`;
                 `t:B`; `om:(B->B)->bool`]
    CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `t:B`; `s:C`; `D:C->C`; `g:B`]
    CURVE_PULLBACK_DIFF_TAME_CORE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* On a curve where d(uniformizer) spans Omega at every place, with values   *)
(* at units integral and in the tame case, at every place w of l': the       *)
(* pullback of a nonzero om0 is nonzero and the order formula holds at w     *)
let CURVE_PULLBACK_DIFF_TAME_CURVE = prove
 (`!k l l' (h:A->B) (j:B->C) om0 w.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        algebraic_extension (l,l') j /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h))) /\
        curve_over (k,l') (j o h) /\
        (!w. curve_place (k,l') (j o h) w
             ==> module_span l' (kahler_module (k,l') (j o h))
                  {kahler_d (k,l') (j o h) (curve_uniformizer l' w)} =
                 group_carrier(FST(kahler_module (k,l') (j o h)))) /\
        (!w u. curve_place (k,l') (j o h) w /\ u IN ring_carrier l' /\
               ~(u = ring_0 l') /\ curve_ord l' w u = &0
               ==> curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                    (kahler_d (k,l') (j o h) u) = ring_0 l' \/
                   &0 <= curve_ord l' w
                          (curve_kahler_coeff (k,l') (j o h)
                            (curve_uniformizer l' w)
                            (kahler_d (k,l') (j o h) u))) /\
        (!w. curve_place (k,l') (j o h) w
             ==> ~(ring_of_num l'
                    (ramification_index
                      (subring_generated l
                       {y | y IN ring_carrier l /\ j y IN w},
                       subring_generated l' w) j
                      {y | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                   ring_0 l')) /\
        om0 IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om0 = group_id(FST(kahler_module (k,l) h))) /\
        curve_place (k,l') (j o h) w
        ==> ~(kahler_lift (k,l) h
               (FST(kahler_module (k,l') (j o h)),
                \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
               (\z. kahler_d (k,l') (j o h) (j z)) om0 =
              group_id(FST(kahler_module (k,l') (j o h)))) /\
            curve_ord l' w
             (curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
               (kahler_lift (k,l) h
                 (FST(kahler_module (k,l') (j o h)),
                  \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
                 (\z. kahler_d (k,l') (j o h) (j z)) om0)) =
            &(ramification_index
               (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                subring_generated l' w) j
               {y | y IN w /\
                    (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l {y | y IN ring_carrier l /\ j y IN w}
             (curve_kahler_coeff (k,l) h
              (curve_uniformizer l {y | y IN ring_carrier l /\ j y IN w})
               om0) +
            (&(ramification_index
                (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                 subring_generated l' w) j
                {y | y IN w /\
                     (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num l'
      (ramification_index
        (subring_generated l {y | y IN ring_carrier l /\ (j:B->C) y IN w},
         subring_generated l' w) j
        {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
      ring_0 l')`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier l' /\ ~(u = ring_0 l') /\ curve_ord l' w u = &0
        ==> curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B))
             (curve_uniformizer l' w) (kahler_d (k,l') (j o h) u) =
            ring_0 l' \/
            &0 <= curve_ord l' w
                   (curve_kahler_coeff (k,l') (j o h)
                     (curve_uniformizer l' w) (kahler_d (k,l') (j o h) u))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span l' (kahler_module (k,l') ((j:B->C) o (h:A->B)))
     {kahler_d (k,l') (j o h) (curve_uniformizer l' w)} =
    group_carrier(FST(kahler_module (k,l') (j o h)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span l (kahler_module (k,l) (h:A->B))
     {kahler_d (k,l) h (curve_uniformizer l v)} =
    group_carrier(FST(kahler_module (k,l) h))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated (l:B ring) v,subring_generated (l':C ring) w)
         (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  THEN
  ABBREV_TAC `t = curve_uniformizer (l:B ring) v` THEN
  ABBREV_TAC `s = curve_uniformizer (l':C ring) w` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                 `om0:(B->B)->bool`] KAHLER_SPAN_D_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
    CURVE_KAHLER_D_NONZERO_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `s:C`;
                 `kahler_d (k,l') ((j:B->C) o (h:A->B)) z0`]
    KAHLER_SPAN_D_NONZERO) THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `s:C`]
    CURVE_KAHLER_COEFF_IS_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier l'
        ==> SND(kahler_module (k,l') ((j:B->C) o (h:A->B)))
             (curve_kahler_coeff (k,l') (j o h) s (kahler_d (k,l') (j o h) f))
             (kahler_d (k,l') (j o h) s) =
            kahler_d (k,l') (j o h) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_KAHLER_COEFF_CURVE THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `g = curve_kahler_coeff (k,l) (h:A->B) t om0` THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(om0 = group_id(FST(kahler_module (k,l) (h:A->B))))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                   `om0:(B->B)->bool`] CURVE_KAHLER_COEFF_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0; KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                 `om0:(B->B)->bool`] CURVE_KAHLER_COEFF_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `t:B`; `s:C`;
                 `\f. curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B)) s
                       (kahler_d (k,l') (j o h) f)`; `g:B`]
    CURVE_PULLBACK_DIFF_TAME_CORE) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CURVE_PULLBACK_DIFF_NONZERO_TAME = prove
 (`!k l l' (h:A->B) (j:B->C) w0 om0.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        algebraic_extension (l,l') j /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h))) /\
        curve_over (k,l') (j o h) /\
        (!w. curve_place (k,l') (j o h) w
             ==> module_span l' (kahler_module (k,l') (j o h))
                  {kahler_d (k,l') (j o h) (curve_uniformizer l' w)} =
                 group_carrier(FST(kahler_module (k,l') (j o h)))) /\
        (!w u. curve_place (k,l') (j o h) w /\ u IN ring_carrier l' /\
               ~(u = ring_0 l') /\ curve_ord l' w u = &0
               ==> curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                    (kahler_d (k,l') (j o h) u) = ring_0 l' \/
                   &0 <= curve_ord l' w
                          (curve_kahler_coeff (k,l') (j o h)
                            (curve_uniformizer l' w)
                            (kahler_d (k,l') (j o h) u))) /\
        (!w. curve_place (k,l') (j o h) w
             ==> ~(ring_of_num l'
                    (ramification_index
                      (subring_generated l
                       {y | y IN ring_carrier l /\ j y IN w},
                       subring_generated l' w) j
                      {y | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                   ring_0 l')) /\
        curve_place (k,l') (j o h) w0 /\
        om0 IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om0 = group_id(FST(kahler_module (k,l) h)))
        ==> ~(kahler_lift (k,l) h
               (FST(kahler_module (k,l') (j o h)),
                \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
               (\z. kahler_d (k,l') (j o h) (j z)) om0 =
              group_id(FST(kahler_module (k,l') (j o h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `om0:(B->B)->bool`; `w0:C->bool`]
    CURVE_PULLBACK_DIFF_TAME_CURVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

let CURVE_ORD_DIFFERENTIAL_MAP_TAME = prove
 (`!k l l' (h:A->B) (j:B->C) om0 w.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        algebraic_extension (l,l') j /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h))) /\
        curve_over (k,l') (j o h) /\
        (!w. curve_place (k,l') (j o h) w
             ==> module_span l' (kahler_module (k,l') (j o h))
                  {kahler_d (k,l') (j o h) (curve_uniformizer l' w)} =
                 group_carrier(FST(kahler_module (k,l') (j o h)))) /\
        (!w u. curve_place (k,l') (j o h) w /\ u IN ring_carrier l' /\
               ~(u = ring_0 l') /\ curve_ord l' w u = &0
               ==> curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                    (kahler_d (k,l') (j o h) u) = ring_0 l' \/
                   &0 <= curve_ord l' w
                          (curve_kahler_coeff (k,l') (j o h)
                            (curve_uniformizer l' w)
                            (kahler_d (k,l') (j o h) u))) /\
        (!w. curve_place (k,l') (j o h) w
             ==> ~(ring_of_num l'
                    (ramification_index
                      (subring_generated l
                       {y | y IN ring_carrier l /\ j y IN w},
                       subring_generated l' w) j
                      {y | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                   ring_0 l')) /\
        om0 IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om0 = group_id(FST(kahler_module (k,l) h))) /\
        curve_place (k,l') (j o h) w
        ==> curve_ord l' w
             (curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
               (kahler_lift (k,l) h
                 (FST(kahler_module (k,l') (j o h)),
                  \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
                 (\z. kahler_d (k,l') (j o h) (j z)) om0)) =
            &(ramification_index
               (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                subring_generated l' w) j
               {y | y IN w /\
                    (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l {y | y IN ring_carrier l /\ j y IN w}
             (curve_kahler_coeff (k,l) h
              (curve_uniformizer l {y | y IN ring_carrier l /\ j y IN w})
               om0) +
            (&(ramification_index
                (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                 subring_generated l' w) j
                {y | y IN w /\
                     (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) - &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP
      CURVE_PULLBACK_DIFF_TAME_CURVE));;

(* ------------------------------------------------------------------------- *)
(* Ramification divisors and degrees                                         *)
(* ------------------------------------------------------------------------- *)

(* The pullback of a differential is a differential of l'                    *)
let CURVE_PULLBACK_DIFF_IN_CARRIER = prove
 (`!k l l' (h:A->B) (j:B->C) om.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        ring_homomorphism (l,l') j /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> kahler_lift (k,l) h
             (FST(kahler_module (k,l') (j o h)),
              \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
             (\z. kahler_d (k,l') (j o h) (j z)) om IN
            group_carrier(FST(kahler_module (k,l') (j o h)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l':C ring`; `h:A->B`;
                 `(j:B->C) o (h:A->B)`; `I:A->A`; `j:B->C`]
    KAHLER_BASE_CHANGE_MAP_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM; I_THM; RING_HOMOMORPHISM_I;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `om:(B->B)->bool`) THEN ASM_REWRITE_TAC[]);;

(* A divisor with value f w at the places and 0 elsewhere has as degree the  *)
(* sum of f w deg w over all places (an isum over an infinite set, reduced   *)
(* to the finite support)                                                    *)
let CURVE_DIVISOR_DEGREE_ISUM = prove
 (`!k l (h:A->B) d (f:(B->bool)->int).
        (!w. dest_frag d w = if curve_place (k,l) h w then f w else &0)
        ==> curve_divisor_degree (k,l) h d =
            isum {w | curve_place (k,l) h w}
             (\w. f w * &(curve_place_degree (k,l) h w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_degree] THEN
  TRANS_TAC EQ_TRANS
   `isum {w | curve_place (k,l) (h:A->B) w}
     (\w. dest_frag (d:(B->bool)frag) w * &(curve_place_degree (k,l) h w))`
  THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
    ASM_REWRITE_TAC[frag_support; IN_ELIM_THM; SUBSET] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INT_MUL_LZERO];
    MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]]);;

(* The ramification divisor: c' - j*(c) has value e_w - 1 at each place w    *)
(* of l' and 0 elsewhere, for c, c' the divisors of om0 and of its pullback  *)
let CURVE_RAMIFICATION_DIVISOR_TAME = prove
 (`!k l l' (h:A->B) (j:B->C) om0 c c'.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        algebraic_extension (l,l') j /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h))) /\
        curve_over (k,l') (j o h) /\
        (!w. curve_place (k,l') (j o h) w
             ==> module_span l' (kahler_module (k,l') (j o h))
                  {kahler_d (k,l') (j o h) (curve_uniformizer l' w)} =
                 group_carrier(FST(kahler_module (k,l') (j o h)))) /\
        finite_extension (l,l') j /\
        (!w u. curve_place (k,l') (j o h) w /\ u IN ring_carrier l' /\
               ~(u = ring_0 l') /\ curve_ord l' w u = &0
               ==> curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                    (kahler_d (k,l') (j o h) u) = ring_0 l' \/
                   &0 <= curve_ord l' w
                          (curve_kahler_coeff (k,l') (j o h)
                            (curve_uniformizer l' w)
                            (kahler_d (k,l') (j o h) u))) /\
        (!w. curve_place (k,l') (j o h) w
             ==> ~(ring_of_num l'
                    (ramification_index
                      (subring_generated l
                       {y | y IN ring_carrier l /\ j y IN w},
                       subring_generated l' w) j
                      {y | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                   ring_0 l')) /\
        om0 IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om0 = group_id(FST(kahler_module (k,l) h))) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag c w =
                 curve_ord l w
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                    om0)) /\
        c' IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
        (!w. curve_place (k,l') (j o h) w
             ==> dest_frag c' w =
                 curve_ord l' w
                  (curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                    (kahler_lift (k,l) h
                      (FST(kahler_module (k,l') (j o h)),
                       \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
                      (\z. kahler_d (k,l') (j o h) (j z)) om0)))
        ==> !w. dest_frag
                 (frag_sub c' (curve_divisor_pullback (k,l,l') h j c)) w =
                if curve_place (k,l') (j o h) w
                then &(ramification_index
                        (subring_generated l
                          {y | y IN ring_carrier l /\ j y IN w},
                         subring_generated l' w) j
                        {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) - &1
                else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:C->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `c:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_CASES_TAC `curve_place (k,l') ((j:B->C) o (h:A->B)) w` THEN
  ASM_REWRITE_TAC[DEST_FRAG_SUB] THENL
   [ALL_TAC;
    UNDISCH_TAC
     `(c':(C->bool)frag) IN group_carrier
       (free_abelian_group {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support]
        THEN
    DISCH_THEN(MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `om0:(B->B)->bool`; `w:C->bool`]
    CURVE_ORD_DIFFERENTIAL_MAP_TAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_ACCEPT_TAC
   (INT_ARITH `!a b x:int. a = b * x + (b - &1) ==> a - b * x = b - &1`));;

(* ------------------------------------------------------------------------- *)
(* The Riemann-Hurwitz formula, tame case                                    *)
(* ------------------------------------------------------------------------- *)

(* c and c' are the divisors of om0 and of its image                         *)
let CURVE_RIEMANN_HURWITZ_TAME = prove
 (`!k l l' (h:A->B) (j:B->C) om0 c c'.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        algebraic_extension (l,l') j /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h))) /\
        curve_over (k,l') (j o h) /\
        (!w. curve_place (k,l') (j o h) w
             ==> module_span l' (kahler_module (k,l') (j o h))
                  {kahler_d (k,l') (j o h) (curve_uniformizer l' w)} =
                 group_carrier(FST(kahler_module (k,l') (j o h)))) /\
        curve_has_canonical_divisor (k,l) h /\
        curve_has_canonical_divisor (k,l') (j o h) /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        (!w u. curve_place (k,l') (j o h) w /\ u IN ring_carrier l' /\
               ~(u = ring_0 l') /\ curve_ord l' w u = &0
               ==> curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                    (kahler_d (k,l') (j o h) u) = ring_0 l' \/
                   &0 <= curve_ord l' w
                          (curve_kahler_coeff (k,l') (j o h)
                            (curve_uniformizer l' w)
                            (kahler_d (k,l') (j o h) u))) /\
        (!w. curve_place (k,l') (j o h) w
             ==> ~(ring_of_num l'
                    (ramification_index
                      (subring_generated l
                       {y | y IN ring_carrier l /\ j y IN w},
                       subring_generated l' w) j
                      {y | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                   ring_0 l')) /\
        om0 IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om0 = group_id(FST(kahler_module (k,l) h))) /\
        ~(kahler_lift (k,l) h
           (FST(kahler_module (k,l') (j o h)),
            \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
           (\z. kahler_d (k,l') (j o h) (j z)) om0 =
          group_id(FST(kahler_module (k,l') (j o h)))) /\
        c IN group_carrier
              (free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag c w =
                 curve_ord l w
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                    om0)) /\
        c' IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
        (!w. curve_place (k,l') (j o h) w
             ==> dest_frag c' w =
                 curve_ord l' w
                  (curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                    (kahler_lift (k,l) h
                      (FST(kahler_module (k,l') (j o h)),
                       \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
                      (\z. kahler_d (k,l') (j o h) (j z)) om0))) /\
        curve_divisor_degree (k,l) h c = &2 * &(curve_genus (k,l) h) - &2 /\
        curve_divisor_degree (k,l') (j o h) c' =
        &2 * &(curve_genus (k,l') (j o h)) - &2
        ==> &2 * &(curve_genus (k,l') (j o h)) - &2 =
            &(extension_degree (l,l') j) * (&2 * &(curve_genus (k,l) h) - &2) +
            isum {w | curve_place (k,l') (j o h) w}
             (\w. (&(ramification_index
                     (subring_generated l
                      {y | y IN ring_carrier l /\ j y IN w},
                      subring_generated l' w) j
                     {y | y IN w /\
                          (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) - &1) *
                  &(curve_place_degree (k,l') (j o h) w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `om0:(B->B)->bool`; `c:(B->bool)frag`; `c':(C->bool)frag`]
    CURVE_RAMIFICATION_DIVISOR_TAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_DIVISOR_DEGREE_ISUM) THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `c:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_DEGREE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Pullbacks of differentials: linearity, composition, regular               *)
(* differentials                                                             *)
(* ------------------------------------------------------------------------- *)

(* Regular differentials pull back to regular differentials along an         *)
(* algebraic j into l' with a base map h' that agrees with j o h on k (k     *)
(* perfect, l' finite over some k(x')): for a place w of l' and v below it,  *)
(* om = f dt with f in v, its image is j(f) d(j t) = (j(f) c) ds with c the  *)
(* coefficient of d(j t) on ds, integral at w (no curve hypotheses on l)     *)
let CURVE_PULLBACK_DIFF_REGULAR_GEN = prove
 (`!k l l' (h:A->B) (h':A->C) (j:B->C) x' om.
        perfect_field k /\ field_extension (k,l) h /\
        field_extension (k,l') h' /\ algebraic_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h' c) /\
        x' IN ring_carrier l' /\
        finite_extension
         (subfield_generated l' (x' INSERT IMAGE h' (ring_carrier k)),l') I /\
        om IN
         {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
              !v. curve_place (k,l) h v
                  ==> ?f. f IN v /\
                          z = SND(kahler_module (k,l) h) f
                               (kahler_d (k,l) h (curve_uniformizer l v))}
        ==> kahler_lift (k,l) h
             (FST(kahler_module (k,l') h'),
              \a y. SND(kahler_module (k,l') h') (j a) y)
             (\z. kahler_d (k,l') h' (j z)) om IN
             {z | z IN group_carrier(FST(kahler_module (k,l') h')) /\
                  !v. curve_place (k,l') h' v
                      ==> ?f. f IN v /\
                              z = SND(kahler_module (k,l') h') f
                                   (kahler_d (k,l') h'
                                    (curve_uniformizer l' v))}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> (j:B->C) y IN ring_carrier l'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l':C ring`; `h:A->B`;
                 `h':A->C`; `I:A->A`; `j:B->C`]
    KAHLER_BASE_CHANGE_MAP_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_I;
                 I_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `pb = kahler_lift (k,l) (h:A->B)
          (FST(kahler_module (k,l') (h':A->C)),
           \a y. SND(kahler_module (k,l') h') ((j:B->C) a) y)
          (\z. kahler_d (k,l') h' (j z))` THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
      THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `h':A->C`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{x | x IN ring_carrier l /\ (j:B->C) x IN w}`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `{x | x IN ring_carrier l /\ (j:B->C) x IN w}`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC
   `t = curve_uniformizer l {x | x IN ring_carrier l /\ (j:B->C) x IN w}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `w:C->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `s = curve_uniformizer l' (w:C->bool)` THEN
  SUBGOAL_THEN
   `(pb:((B->B)->bool)->((C->C)->bool))
     (SND(kahler_module (k,l) h) f (kahler_d (k,l) (h:A->B) t)) =
    SND(kahler_module (k,l') h') ((j:B->C) f)
     (kahler_d (k,l') (h':A->C) (j t))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord l' w ((j:B->C) t)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `x':C`; `w:C->bool`;
                 `s:C`; `(j:B->C) t`] CURVE_KAHLER_COEFF_D_INTEGRAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_kahler_coeff (k,l') (h':A->C) s (kahler_d (k,l') h' ((j:B->C) t))
    IN w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `x':C`; `w:C->bool`;
                 `s:C`; `kahler_d (k,l') (h':A->C) ((j:B->C) t)`]
    CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; KAHLER_D_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC
   `ring_mul l' ((j:B->C) f)
     (curve_kahler_coeff (k,l') (h':A->C) s
       (kahler_d (k,l') h' (j t)))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l') (h':A->C) w`)) THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC KAHLER_MODULE_MUL_SMUL THEN
  ASM_SIMP_TAC[CURVE_KAHLER_COEFF_IN_CARRIER; KAHLER_D_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Values at a place, and the pullback of f dz                               *)
(* ------------------------------------------------------------------------- *)

(* The pullback of f dz along a square j(h c) = h'(c) is j(f) d(j z)         *)
let KAHLER_PULLBACK_SMUL_D_GEN = prove
 (`!k l l' (h:A->B) (h':A->C) (j:B->C) f z.
        field_extension (k,l) h /\ field_extension (k,l') h' /\
        field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h' c) /\
        f IN ring_carrier l /\ z IN ring_carrier l
        ==> kahler_lift (k,l) h
             (FST(kahler_module (k,l') h'),
              \a y. SND(kahler_module (k,l') h') (j a) y)
             (\z. kahler_d (k,l') h' (j z))
             (SND(kahler_module (k,l) h) f (kahler_d (k,l) h z)) =
            SND(kahler_module (k,l') h') (j f) (kahler_d (k,l') h' (j z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l':C ring`; `h:A->B`;
                 `h':A->C`; `I:A->A`; `j:B->C`]
    KAHLER_BASE_CHANGE_MAP_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_I;
                  field_extension];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]);;
