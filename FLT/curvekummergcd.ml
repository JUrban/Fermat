(* ========================================================================= *)
(* The ramification of a Kummer cover, with no new constant. For k           *)
(* algebraically closed, n invertible in k, b a nonzero element of l and l'  *)
(* the splitting extension of X^n - b over l, the ramification index of a    *)
(* place w of l' over its restriction v is n DIV gcd(n,|ord_v b|).           *)
(*                                                                           *)
(* Route (through the stabilizer): a root c of X^n - b generates l' over l,  *)
(* since every other root is c times an n-th root of unity of l', the image  *)
(* of one of k (KUMMER_SPLITTING_ROOT_GALOIS); so l'/l is finite and Galois  *)
(* (KUMMER_EXTENSION_ABELIAN). Every place has degree 1, so e = |Stab(w)|    *)
(* (CURVE_GALOIS_STABILIZER_CARD with f = 1).                                *)
(* With m = ord_v b and d = gcd(n,|m|), e m = n ord_w c gives m = d m', e m' *)
(* = q ord_w c and q | e for q = n DIV d (KUMMER_RAMIFICATION_GCD_ARITH).    *)
(* For u in l of order -m' at v, y = c^q j(u) is a unit at w; an element s   *)
(* of the stabilizer multiplies c by a constant n-th root of unity z, so s y *)
(* = z^q y, and the value of y at w forces z^q = 1; s |-> s(c)/c is          *)
(* injective into the q-th roots of unity of l', so |Stab(w)| <= q           *)
(* (CURVE_KUMMER_STABILIZER_BOUND) and e = q.                                *)
(*                                                                           *)
(* Some hypotheses are kept where the proof does not need them:              *)
(* extension_degree (l,l') j = n (the formula holds for every Kummer cover)  *)
(* and finite_extension (l,l') j (it follows from the splitting hypothesis). *)
(* ========================================================================= *)

needs "FLT/curvekummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Arithmetic, the root and the stabilizer bound                             *)
(* ------------------------------------------------------------------------- *)

(* e m = n r with n nonzero: for d = gcd(n,|m|) and q = n DIV d, m = d m',   *)
(* e m' = q r, q divides e and q is nonzero                                  *)
let KUMMER_RAMIFICATION_GCD_ARITH = prove
 (`!n (m:int) (r:int) e d q.
        ~(n = 0) /\ &e * m = &n * r /\
        d = gcd(n,num_of_int(abs m)) /\ q = n DIV d
        ==> ?m'. m = &d * m' /\ &e * m' = &q * r /\ q divides e /\
                 ~(q = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int(abs m)):int = abs m` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:num) divides n /\ d divides num_of_int(abs m) /\ ~(d = 0) /\
    n divides d * e`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `q = n DIV d`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o
      check (fun th -> concl th = `d = gcd(n,num_of_int(abs m))`)) THEN
    ASM_REWRITE_TAC[GCD; GCD_ZERO] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!(n:num) a e d. d = gcd(n,a) /\ n divides e * a
                      ==> n divides d * e`) THEN
    EXISTS_TAC `num_of_int(abs m)` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `abs(r:int)` THEN
    MP_TAC(AP_TERM `abs:int->int` (ASSUME `&e * m:int = &n * r`)) THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> concl th = `d = gcd(n,num_of_int(abs m))`)) THEN
  SUBGOAL_THEN `(q:num) divides e /\ n = q * d /\ ~(q = 0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> concl th = `q = n DIV d`)) THEN
    ASM_SIMP_TAC[DIVIDES_DIV_DIVIDES] THEN
    ASM_SMT_TAC[DIVIDES_DIV_MULT; MULT_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `q = n DIV d`)) THEN
  SUBGOAL_THEN `(&d:int) divides m` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> concl th = `&(num_of_int(abs m)):int = abs m`)) THEN
    ASM_REWRITE_TAC[GSYM num_divides];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `m':int`) THEN EXISTS_TAC `m':int` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INT_RING
   `!(d:int) e m' q r. ~(d = &0) /\ e * (d * m') = (q * d) * r
                       ==> e * m' = q * r`) THEN
  EXISTS_TAC `&d:int` THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_MUL] THEN
  REWRITE_TAC[SYM(ASSUME `m:int = &d * m'`); SYM(ASSUME `n = q * (d:num)`)]
  THEN ASM_REWRITE_TAC[]);;

(* A root c of X^n - b in its splitting extension l' (n invertible in the    *)
(* algebraically closed k, b nonzero): l' = l(c) is finite Galois over l     *)
let KUMMER_SPLITTING_ROOT_GALOIS = prove
 (`!k l l' (h:A->B) (j:B->C) n b.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (k,l') (j o h) /\
        ~(ring_of_num k n = ring_0 k) /\
        b IN ring_carrier l /\ ~(b = ring_0 l) /\
        splitting_extension (l,l') j
         (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l b))
        ==> ?c. c IN ring_carrier l' /\ ~(c = ring_0 l') /\
                ring_pow l' c n = j b /\
                subfield_generated l' (c INSERT IMAGE j (ring_carrier l)) =
                l' /\
                finite_extension (l,l') j /\ galois_extension (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k n = ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[splitting_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\ field (l':C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) b IN ring_carrier l' /\ ~(j b = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`; `b:B`] POLY_VAR_POW_SUB_CONST) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l':C ring`;
    `(j:B->C) o poly_sub l (poly_pow l (poly_var l one) n) (poly_const l b)`]
    POLY_SPLITS_HAS_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SPLITTING_EXTENSION_SPLITS) THEN
      REWRITE_TAC[poly_splits_over];
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`;
        `poly_sub l (poly_pow l (poly_var l one) n) (poly_const l (b:B))`]
        POLY_DEG_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l'
        ==> (poly_eval l'
              ((j:B->C) o poly_sub l (poly_pow l (poly_var l one) n)
                                     (poly_const l b)) x = ring_0 l' <=>
             ring_pow l' x n = j b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `n:num`; `b:B`; `x:C`]
      POLY_EVAL_VAR_POW_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l' c n = (j:B->C) b` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0 (l':C ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow l' (ring_0 l') n = (j:B->C) b` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    ALGEBRAICALLY_CLOSED_ROOTS_OF_UNITY_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `n:num`]
    ALGEBRAICALLY_CLOSED_ROOTS_OF_UNITY_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `L0 = subfield_generated l' (c INSERT IMAGE (j:B->C) (ring_carrier l))` THEN
  SUBGOAL_THEN `ring_carrier L0 subfield_of (l':C ring)` ASSUME_TAC THENL
   [EXPAND_TAC "L0" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier L0 /\
    c IN ring_carrier L0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l':C ring`; `c INSERT IMAGE (j:B->C) (ring_carrier l)`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`]
      FIELD_EXTENSION_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(c:C) IN ring_carrier l'` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `L0 = (l':C ring)` ASSUME_TAC THENL
   [EXPAND_TAC "L0" THEN REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP SPLITTING_EXTENSION_GENERATED th)]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow l' x n = (j:B->C) b` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l' (x:C) (ring_inv l' c) IN
      {x | x IN ring_carrier l' /\ ring_pow l' x n = ring_1 l'}`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW; RING_POW_INV] THEN
      MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `IMAGE ((j:B->C) o (h:A->B))
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} =
      {x | x IN ring_carrier l' /\ ring_pow l' x n = ring_1 l'}` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `x = ring_mul l' ((j:B->C)((h:A->B) z0)) c` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th =
        `ring_mul l' (x:C) (ring_inv l' c) = (j:B->C)((h:A->B) z0)`)) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier L0` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `c:C`; `n:num`]
    KUMMER_EXTENSION_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  EXISTS_TAC `c:C` THEN ASM_REWRITE_TAC[]);;

(* For y = c^q j(u) a unit at the degree-1 place w (l' = l(c), c^n in        *)
(* j(l)): an element s of the stabilizer of w multiplies c by a constant     *)
(* root of unity z with z^q = 1, and s |-> s(c) / c is injective, so the     *)
(* stabilizer has at most q elements                                         *)
let CURVE_KUMMER_STABILIZER_BOUND = prove
 (`!k l l' (h:A->B) (j:B->C) n q c u w.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (l,l') j /\ field_extension (k,l') (j o h) /\
        finite_extension (l,l') j /\
        ~(ring_of_num k n = ring_0 k) /\ 1 <= q /\
        c IN ring_carrier l' /\ ~(c = ring_0 l') /\
        subfield_generated l' (c INSERT IMAGE j (ring_carrier l)) = l' /\
        ring_pow l' c n IN IMAGE j (ring_carrier l) /\
        u IN ring_carrier l /\
        ~(ring_mul l' (ring_pow l' c q) (j u) = ring_0 l') /\
        curve_ord l' w (ring_mul l' (ring_pow l' c q) (j u)) = &0 /\
        curve_place (k,l') (j o h) w /\
        curve_place_degree (k,l') (j o h) w = 1
        ==> CARD {s | s IN group_carrier (galois_group (l,l') j) /\
                      IMAGE s w = w} <= q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\ field (l':C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,l') ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) u IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    ALGEBRAICALLY_CLOSED_ROOTS_OF_UNITY_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `y = ring_mul l' (ring_pow l' c q) ((j:B->C) u)` THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier l'` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `y:C`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `w:C->bool`; `y:C`] CURVE_EVAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier (galois_group (l,l') (j:B->C)) /\ IMAGE s w = w
        ==> ring_mul l' (s c) (ring_inv l' c) IN
            {x | x IN ring_carrier l' /\ ring_pow l' x q = ring_1 l'}`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    MP_TAC(ISPECL [`j:B->C`; `s:C->C`; `l:B ring`; `l':C ring`; `c:C`;
                   `n:num`] GALOIS_GROUP_KUMMER_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?z0:A. z0 IN ring_carrier k /\ ring_pow k z0 n = ring_1 k /\
             (h:A->B) z0 = z`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `IMAGE (h:A->B) {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} =
        {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}` THEN
      GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> concl th = `(h:A->B) z0 = z`)) THEN
    SUBGOAL_THEN
     `(j:B->C)((h:A->B) z0) IN ring_carrier l' /\
      (j:B->C)((h:A->B)(ring_pow k z0 q)) = ring_pow l' (j(h z0)) q`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[o_THM] THEN DISCH_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:C->C) y = ring_mul l' ((j:B->C)((h:A->B)(ring_pow k z0 q))) y`
    ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism (l',l') (s:C->C)`); RING_POW] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
         (ASSUME `ring_homomorphism (l',l') (s:C->C)`)] THEN
      MP_TAC(ISPECL [`j:B->C`; `s:C->C`; `l:B ring`; `l':C ring`; `u:B`]
        GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_POW; GSYM RING_MUL_ASSOC; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->C)((h:A->B)(ring_pow k z0 q)) IN w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`] CURVE_PLACE_IMP) THEN
      ASM_SIMP_TAC[o_THM; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `s:C->C`;
                   `I:A->A`; `w:C->bool`; `y:C`] CURVE_EVAL_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; o_THM; I_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`j:B->C`; `s:C->C`; `l:B ring`; `l':C ring`;
                     `(h:A->B) a`] GALOIS_GROUP_FIXES) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[I_THM; ASSUME `IMAGE (s:C->C) w = w`;
       ASSUME `(s:C->C) y =
               ring_mul l' ((j:B->C)((h:A->B)(ring_pow k z0 q))) y`]] THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      concl th = `(j:B->C)((h:A->B)(ring_pow k z0 q)) =
                  ring_pow l' (j(h z0)) q`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `ring_pow k z0 q:A`] CURVE_EVAL_CONST) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(j:B->C)((h:A->B)(ring_pow k z0 q))`; `y:C`]
      CURVE_EVAL_MUL) THEN
    ASM_SIMP_TAC[o_THM; RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k z0 q:A`;
                   `curve_eval (k,l') ((j:B->C) o (h:A->B)) w y`]
      (CONJUNCT1 INTEGRAL_DOMAIN_MUL_EQ_SELF)) THEN
    ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                 RING_MUL_RID] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = {s | s IN group_carrier (galois_group (l,l') (j:B->C)) /\
             IMAGE s w = w}` THEN
  ABBREV_TAC
   `R = {x | x IN ring_carrier l' /\ ring_pow l' x q = ring_1 (l':C ring)}`
  THEN
  SUBGOAL_THEN
   `!s s'. s IN group_carrier (galois_group (l,l') (j:B->C)) /\
           s' IN group_carrier (galois_group (l,l') j) /\
           ring_mul l' (s c) (ring_inv l' c) =
           ring_mul l' (s' c) (ring_inv l' c)
           ==> s = s'`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `s:C->C`; `s':C->C`; `l:B ring`; `l':C ring`;
                   `{c:C}`] GALOIS_GROUP_EQ_ON_GENERATORS) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `IMAGE (j:B->C) (ring_carrier l) UNION {c} =
        c INSERT IMAGE j (ring_carrier l)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      SET_TAC[];
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC [`l':C ring`; `ring_inv l' (c:C)`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_INV; FIELD_INV_EQ_0] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (G:(C->C)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (galois_group (l,l') (j:B->C))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':C ring`; `q:num`] ROOTS_OF_UNITY_BOUND) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD (R:C->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\s:C->C. ring_mul l' (s c) (ring_inv l' (c:C))`;
                 `G:(C->C)->bool`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "G" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer ramification index                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_KUMMER_RAMIFICATION_INDEX_GCD = prove
 (`!k l l' (h:A->B) (j:B->C) n b w.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (k,l') (j o h) /\ curve_over (k,l') (j o h) /\
        ~(ring_of_num k n = ring_0 k) /\
        b IN ring_carrier l /\ ~(b = ring_0 l) /\
        finite_extension (l,l') j /\
        splitting_extension (l,l') j
         (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l b)) /\
        extension_degree (l,l') j = n /\
        curve_place (k,l') (j o h) w
        ==> ramification_index
             (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
              subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
            n DIV
            gcd(n,num_of_int(abs(curve_ord l
                                  {y | y IN ring_carrier l /\ j y IN w} b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k n = ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[splitting_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `n:num`; `b:B`] KUMMER_SPLITTING_ROOT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,l') ((j:B->C) o (h:A->B)) w = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_over (k,l') ((j:B->C) o (h:A->B))` THEN
    REWRITE_TAC[curve_over] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `residue_degree (subring_generated l v,subring_generated l' w) (j:B->C)
     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
    ASM_REWRITE_TAC[MULT_EQ_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`] CURVE_GALOIS_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `e = ramification_index (subring_generated l v,subring_generated l' w)
         (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  THEN
  ABBREV_TAC `m = curve_ord l v (b:B)` THEN
  ABBREV_TAC `d = gcd(n,num_of_int(abs(m:int)))` THEN
  ABBREV_TAC `q = n DIV d` THEN
  SUBGOAL_THEN `&e * m = &n * curve_ord l' w (c:C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `b:B`] CURVE_ORD_RESTRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `c:C`; `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `m:int`; `curve_ord l' w (c:C)`; `e:num`; `d:num`;
                 `q:num`] KUMMER_RAMIFICATION_GCD_ARITH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':int` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `m:int = &d * m'`))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `--m':int`]
    CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(j:B->C) u IN ring_carrier l' /\ ~(j u = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                  field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow l' (c:C) q = ring_0 l')` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul l' (ring_pow l' c q) ((j:B->C) u) = ring_0 l') /\
    curve_ord l' w (ring_mul l' (ring_pow l' c q) ((j:B->C) u)) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `ring_pow l' (c:C) q`; `(j:B->C) u`]
      CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `c:C`; `q:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `u:B`] CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&e * m' = &q * curve_ord l' w (c:C)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `n:num`; `q:num`; `c:C`; `u:B`; `w:C->bool`]
    CURVE_KUMMER_STABILIZER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~((q:num) = 0)` THEN ARITH_TAC;
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  UNDISCH_TAC `(q:num) divides e` THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  UNDISCH_TAC `(e:num) <= q` THEN UNDISCH_TAC `0 < (e:num)` THEN ARITH_TAC);;
