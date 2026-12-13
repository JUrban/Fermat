(* ========================================================================= *)
(* The descent of n-torsion along a constant field extension, with no new    *)
(* constant. For k algebraically closed of characteristic 0, k' an           *)
(* algebraically closed extension, l' = k'(l) and Pic0(l')[n] finite, a      *)
(* divisor d' of l' with n d' principal is, up to a principal divisor        *)
(* div(f0) of l', the lift of a divisor d of l with n d principal            *)
(* (CURVE_BASE_CHANGE_TORSION_DESCENT).                                      *)
(*                                                                           *)
(* Route: with N = M! for M = #Pic0(l')[n], the pigeonhole on the classes of *)
(* g^q d' - d' in Pic0(l')[n] makes g^N d' - d' principal for every          *)
(* semilinear g of l' (CURVE_PIC0_TORSION_FACTORIAL_PRINCIPAL). For p0 the   *)
(* lift of a place of l and c0 = d' - deg(d') p0, Riemann's inequality gives *)
(* the least r with L(c0 + r p0) nonzero, and then L(c0 + r p0) is the line  *)
(* through some fr (CURVE_REDUCED_DIVISOR_EXISTS; read off the values at     *)
(* p0). The divisor a = c0 + r p0 + div(fr) is invariant under g^N whenever  *)
(* g fixes j(l), as g^N fixes p0 (CURVE_REDUCED_DIVISOR_INVARIANT).          *)
(* At a place w of l' over no place of l, j(x) has a value t in k'           *)
(* transcendental over k (CURVE_BASE_CHANGE_NEW_PLACE_VALUE); an             *)
(* automorphism of k' over k with t |-> t + 1                                *)
(* (ALGEBRAICALLY_CLOSED_TRANSLATION_AUTOMORPHISM: a transcendence basis     *)
(* through t, the rational function fields K1(t) = K1(t + 1), the uniqueness *)
(* of algebraic closures) extends to l' fixing j(l)                          *)
(* (CURVE_SEMILINEAR_EXTEND_BASE), and its powers g^(N m) move w to          *)
(* infinitely many places, all in the finite support of a, unless a vanishes *)
(* at w (CURVE_SEMILINEAR_ORBIT_VANISHES). So d' + div(fr) vanishes at the   *)
(* new places, its values at the lifts define d                              *)
(* (CURVE_BASE_CHANGE_DESCENT_DIVISOR), and n d is principal by principal    *)
(* descent (CURVE_BASE_CHANGE_PRINCIPAL_DESCENT); f0 = 1/fr.                 *)
(*                                                                           *)
(* Some hypotheses are kept where the proof does not need them: ~(n = 0).    *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 25 theorems of this file are kept.   *)

needs "FLT/curvebcprincipal.ml";;
needs "FLT/curveconstaut.ml";;
needs "FLT/curvefrobdivisor.ml";;

(* The class of a degree-0 divisor e with n e principal lies in Pic0[n]      *)
let CURVE_PIC0_TORSION_COSET = prove
 (`!k l (h:A->B) n e.
        field l /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h e = &0 /\
        frag_cmul (&n) e IN curve_principal_divisors (k,l) h
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) e IN
            {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
    EXISTS_TAC `e:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_pic0] THEN
  REWRITE_TAC[GSYM(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `{d | curve_divisor_degree (k,l) (h:A->B) d = &0}`]
   RIGHT_COSET_SUBGROUP_GENERATED)] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      {d | curve_divisor_degree (k,l) h d = &0}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `e:(B->bool)frag`; `n:num`] QUOTIENT_GROUP_POW_EQ_ID) THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
               GROUP_POW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; CURVE_DIVISOR_DEGREE_CMUL;
                  INT_MUL_RZERO]);;

(* If L(d - p) = 0 at a place p of degree 1, then L(d) is the line through   *)
(* any nonzero element of it                                                 *)
let CURVE_LSPACE_LINE_OF_ZERO_SUB = prove
 (`!k l (h:A->B) d p fr.
        field_extension (k,l) h /\ curve_place (k,l) h p /\
        curve_place_degree (k,l) h p = 1 /\
        fr IN curve_lspace (k,l) h d /\ ~(fr = ring_0 l) /\
        curve_lspace (k,l) h (frag_sub d (frag_of p)) = {ring_0 l}
        ==> !f. f IN curve_lspace (k,l) h d
                ==> ?a. a IN ring_carrier k /\ f = ring_mul l (h a) fr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN curve_lspace (k,l) (h:A->B) d /\ ~(g = ring_0 l)
        ==> curve_ord l p g = --(dest_frag d p)`
  (LABEL_TAC "ex") THENL
   [X_GEN_TAC `g:B` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `curve_lspace (k,l) (h:A->B) (frag_sub d (frag_of p)) = {ring_0 l}` THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B`) THEN ASM_REWRITE_TAC[IN_SING] THEN
    UNDISCH_TAC `(g:B) IN curve_lspace (k,l) (h:A->B) d` THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(curve_ord l p (g:B) = --dest_frag d p)` THEN
      INT_ARITH_TAC;
      INT_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `f:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `f:B = ring_0 l` THENL
   [EXISTS_TAC `ring_0 k:A` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    SUBGOAL_THEN `(fr:B) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(fr:B) IN curve_lspace (k,l) (h:A->B) d` THEN
      SIMP_TAC[curve_lspace; IN_ELIM_THM];
      ASM_SIMP_TAC[RING_0; RING_MUL_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fr:B) IN ring_carrier l /\ (f:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(fr:B) IN curve_lspace (k,l) (h:A->B) d`;
      `(f:B) IN curve_lspace (k,l) (h:A->B) d`] THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord l p (f:B) = --(dest_frag d p) /\
    curve_ord l p (fr:B) = --(dest_frag d p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "ex" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (f:B) (ring_inv l fr) IN ring_carrier l /\
    ~(ring_mul l (f:B) (ring_inv l fr) = ring_0 l) /\
    ring_mul l (ring_mul l (f:B) (ring_inv l fr)) fr = f /\
    curve_ord l p (ring_mul l (f:B) (ring_inv l fr)) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `f:B`;
                   `ring_inv l fr:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `fr:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul l (f:B) (ring_inv l fr)` THEN
  SUBGOAL_THEN `(z:B) IN p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `z:B`]
      CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `z:B`;
                 `curve_eval (k,l) (h:A->B) p z`] CURVE_HAS_VALUE_EVAL) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) p z` THEN
  DISCH_TAC THEN EXISTS_TAC `a:A` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul l (z:B) fr = f`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = ring_add l (f:B) (ring_mul l ((h:A->B) (ring_neg k a)) fr)` THEN
  SUBGOAL_THEN `(g:B) IN curve_lspace (k,l) (h:A->B) d` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC CURVE_LSPACE_LINEAR THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `g = ring_mul l (ring_sub l (z:B) ((h:A->B) a)) fr`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    SUBGOAL_THEN `(h:A->B)(ring_neg k a) = ring_neg l (h a)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_NEG) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul l (z:B) fr = f`)) THEN
    MP_TAC(RING_RULE
     `ring_add (l:B ring) (ring_mul l z fr)
        (ring_mul l (ring_neg l ((h:A->B) a)) fr) =
      ring_mul l (ring_sub l z (h a)) fr`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_sub l (z:B) ((h:A->B) a) = ring_0 l` THENL
   [UNDISCH_TAC `&0 < curve_ord l p (ring_sub l (z:B) ((h:A->B) a))` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l p (g:B) = --(dest_frag d p)` MP_TAC THENL
   [USE_THEN "ex" MATCH_MP_TAC THEN ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                 `ring_sub l (z:B) ((h:A->B) a)`; `fr:B`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  UNDISCH_TAC `&0 < curve_ord l p (ring_sub l (z:B) ((h:A->B) a))` THEN
  INT_ARITH_TAC);;

(* A degree-0 divisor c and a place p: for the least r with L(c + r p)       *)
(* nonzero, L(c + r p) is a line                                             *)
let CURVE_REDUCED_DIVISOR_EXISTS = prove
 (`!k l (h:A->B) x c p.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h c = &0 /\ curve_place (k,l) h p
        ==> ?r fr. fr IN curve_lspace (k,l) h
                         (frag_add c (frag_cmul (&r) (frag_of p))) /\
                   ~(fr = ring_0 l) /\
                   !f. f IN curve_lspace (k,l) h
                              (frag_add c (frag_cmul (&r) (frag_of p)))
                       ==> ?a. a IN ring_carrier k /\
                               f = ring_mul l (h a) fr`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) p = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_LSPACE_FINITE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_LSPACE_ZERO_FINITE THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_RIEMANN_BOUNDED_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `cc:int`) THEN
  SUBGOAL_THEN
   `!r:num.
      frag_add c (frag_cmul (&r) (frag_of p)) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
      curve_divisor_degree (k,l) h (frag_add c (frag_cmul (&r) (frag_of p)))
      = &r`
  (LABEL_TAC "dr") THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM; CURVE_DIVISOR_DEGREE_ADD;
                 CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r:num fr. fr IN curve_lspace (k,l) (h:A->B)
                       (frag_add c (frag_cmul (&r) (frag_of p))) /\
               ~(fr = ring_0 l)`
  MP_TAC THENL
   [EXISTS_TAC `num_of_int(abs cc) + 1` THEN
    MATCH_MP_TAC CURVE_LSPACE_DIMENSION_NONZERO THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dr" (STRIP_ASSUME_TAC o SPEC `num_of_int(abs cc) + 1`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `frag_add c (frag_cmul (&(num_of_int(abs cc) + 1))
                             (frag_of (p:B->bool)))` o
      check (fun th -> is_forall(concl th) &&
               can (find_term ((=) `cc:int`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `fr:B` STRIP_ASSUME_TAC) (LABEL_TAC "min"))) THEN
  MAP_EVERY EXISTS_TAC [`r:num`; `fr:B`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_LSPACE_LINE_OF_ZERO_SUB THEN EXISTS_TAC `p:B->bool` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `r = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC CURVE_LSPACE_EQ_0 THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "dr" (STRIP_ASSUME_TAC o SPEC `0`) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM; CURVE_DIVISOR_DEGREE_SUB;
                 CURVE_DIVISOR_DEGREE_OF] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r0:num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `~((r:num) = 0) ==> ?r0. r = SUC r0`)) THEN
  SUBGOAL_THEN
   `frag_sub (frag_add c (frag_cmul (&(SUC r0)) (frag_of p))) (frag_of p) =
    frag_add c (frag_cmul (&r0) (frag_of (p:B->bool)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_SUB;
                DEST_FRAG_CMUL; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "min" (MP_TAC o SPEC `r0:num`) THEN
  REWRITE_TAC[ARITH_RULE `(r0:num) < SUC r0`; NOT_EXISTS_THM] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_SING] THEN
  EQ_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_0]);;

(* At a place of l' over no place of l, j(l) lies in the place and the       *)
(* nonzero elements of j(l) have order 0                                     *)
let CURVE_BASE_CHANGE_NEW_PLACE_ORD = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) w.
        field_extension (k,l) h /\ field_extension (k,k') i /\
        field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        curve_place (k',l') h' w /\
        (!v. curve_place (k,l) h v
             ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
        ==> (!y. y IN ring_carrier l ==> j y IN w) /\
            (!y. y IN ring_carrier l /\ ~(y = ring_0 l)
                 ==> curve_ord l' w (j y) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l,l') (j:B->D)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier l ==> (j:B->D) y IN w`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{y | y IN ring_carrier l /\ (j:B->D) y IN w} = ring_carrier l`
    MP_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `j:B->D`; `w:D->bool`]
        CURVE_PLACE_RESTRICT_NE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[field_extension; ring_monomorphism];
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC
         `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:B->D) y IN ring_carrier l' /\ ~(j y = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `(j:B->D) y`] CURVE_PLACE_MEM_ORD) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(j:B->D)(ring_inv l y) = ring_inv l' (j y)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l' ((j:B->D) y) IN w` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `ring_inv l' ((j:B->D) y)`] CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `(j:B->D) y`] CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN INT_ARITH_TAC);;

(* At a place of l' over no place of l, j(x) for x transcendental over k     *)
(* has a value t in k' transcendental over k                                 *)
let CURVE_BASE_CHANGE_NEW_PLACE_VALUE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) w x.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\ transcendental_over (k,l) h x /\
        curve_place (k',l') h' w /\
        (!v. curve_place (k,l) h v
             ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
        ==> ?t. transcendental_over (k,k') i t /\
                (ring_sub l' (j x) (h' t) = ring_0 l' \/
                 &0 < curve_ord l' w (ring_sub l' (j x) (h' t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
    CURVE_BASE_CHANGE_NEW_PLACE_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `curve_place_degree (k',l') (h':C->D) w = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_over (k',l') (h':C->D)` THEN
    REWRITE_TAC[curve_over] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o
      CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l,l') (j:B->D)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(j:B->D) x IN ring_carrier l'` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `curve_eval (k',l') (h':C->D) w ((j:B->D) x)` THEN
  ABBREV_TAC `t = curve_eval (k',l') (h':C->D) w ((j:B->D) x)` THEN
  SUBGOAL_THEN `(t:C) IN ring_carrier k'` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D) x) (h' t) = ring_0 l' \/
    &0 < curve_ord l' w (ring_sub l' (j x) ((h':C->D) t))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `(j:B->D) x`; `t:C`] CURVE_HAS_VALUE_EVAL) THEN
    ASM_SIMP_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(j:B->D) x = (h':C->D) t`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(x = h c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
      ASM_SMT_TAC[field_extension; ring_monomorphism];
      MATCH_MP_TAC TRANSCENDENTAL_OVER_NE_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D) x) ((h':C->D) ((i:A->C) c)) =
    j (ring_sub l x ((h:A->B) c))`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
     (ASSUME `(c:A) IN ring_carrier k`) o
      check (fun th -> is_forall(concl th) &&
               can (find_term ((=) `i:A->C`)) (concl th))) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) c) IN ring_carrier l /\
                ~(ring_sub l x ((h:A->B) c) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~((j:B->D) (ring_sub l x ((h:A->B) c)) = ring_0 l')`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[INT_LT_REFL]);;

(* A place of l' over a place v of l is the lift of v                        *)
let CURVE_BASE_CHANGE_LIFT_UNIQUE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) lp.
        (!v. curve_place (k,l) h v
             ==> {y | y IN ring_carrier l /\ j y IN lp v} = v) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v ==> ~(lp v = w))
             ==> (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v)))
        ==> !v w. curve_place (k,l) h v /\ curve_place (k',l') h' w /\
                  {y | y IN ring_carrier l /\ j y IN w} = v
                  ==> w = lp v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "res") (LABEL_TAC "new")) THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:D->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `?u. curve_place (k,l) (h:A->B) u /\ (lp:(B->bool)->D->bool) u = w`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `u:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST_ALL_TAC o SYM))) THEN
    AP_TERM_TAC THEN
    USE_THEN "res" (MP_TAC o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) u`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    USE_THEN "new" (MP_TAC o SPEC `w:D->bool`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[]]);;

(* A divisor of l' read along an injective lift of places is a divisor of    *)
(* l                                                                         *)
let CURVE_BASE_CHANGE_DESCENT_DIVISOR = prove
 (`!k l k' l' (h:A->B) (h':C->D) lp b.
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        b IN group_carrier(free_abelian_group {w | curve_place (k',l') h' w})
        ==> ?r0. r0 IN group_carrier
                         (free_abelian_group {v | curve_place (k,l) h v}) /\
                 !v. curve_place (k,l) h v
                     ==> dest_frag r0 v = dest_frag b (lp v)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `mk_frag (\v:B->bool. if curve_place (k,l) (h:A->B) v
                         then dest_frag (b:(D->bool)frag) (lp v) else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\v:B->bool. if curve_place (k,l) (h:A->B) v
                         then dest_frag (b:(D->bool)frag) (lp v) else &0)) =
    (\v. if curve_place (k,l) h v then dest_frag b (lp v) else &0)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{v | v IN {v | curve_place (k,l) (h:A->B) v} /\
                     (lp:(B->bool)->D->bool) v IN frag_support b}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN
      ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; IN_ELIM_THM];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
      X_GEN_TAC `v:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support; SUBSET] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;
