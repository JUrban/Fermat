(* ========================================================================= *)
(* Linear independence of families of Laurent series under coefficient       *)
(* extension.                                                                *)
(* Let h be a ring                                                           *)
(* homomorphism between fields k and l. A family of Laurent series over k    *)
(* that is linearly independent over k (scalars acting by laurent_const k),  *)
(* in the sum form (every finite subfamily with a vanishing combination has  *)
(* zero coefficients), goes under the coefficient map laurent_coeffmap (k,l) *)
(* h to a family of Laurent series over l that is linearly independent over  *)
(* l, for any index set and for the index sets {i | i < n}. The proof: a     *)
(* nonzero relation over l of the images descends to a nonzero relation over *)
(* k (LCLF_REL, a copy of the helper LCPD_REL of modcurve_polydescent.ml,    *)
(* from LAURENT_COEFFMAP_RING_INDEPENDENT of modcurve_laurentindep.ml).      *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_laurentindep.ml";;

(* ------------------------------------------------------------------------- *)
(* A nonzero relation over l of the coefficient images descends to k.        *)
(* ------------------------------------------------------------------------- *)

let LCLF_REL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (s:X->bool) v (c:X->B).
     field k /\ field l /\ ring_homomorphism(k,l) h /\ FINITE s /\
     (!i. i IN s ==> v i IN ring_carrier(laurent_field k)) /\
     (!i. i IN s ==> c i IN ring_carrier l) /\
     (?i. i IN s /\ ~(c i = ring_0 l)) /\
     ring_sum (laurent_field l) s
       (\i. ring_mul (laurent_field l) (laurent_const l (c i))
              (laurent_coeffmap (k,l) h (v i))) = ring_0(laurent_field l)
     ==> ?d. (!i. i IN s ==> d i IN ring_carrier k) /\
             (?i. i IN s /\ ~(d i = ring_0 k)) /\
             ring_sum (laurent_field k) s
               (\i. ring_mul (laurent_field k) (laurent_const k (d i)) (v i)) =
             ring_0(laurent_field k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?i j. i IN s /\ j IN s /\ ~(i = j) /\
          (v:X->(((1->num)->A)#((1->num)->A)->bool)) i = v j` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:X` (X_CHOOSE_THEN `b:X`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\x:X. if x = a then ring_1 k
                      else if x = b then ring_neg k (ring_1 (k:A ring))
                      else ring_0 k` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
      SIMP_TAC[RING_1; RING_NEG; RING_0];
      EXISTS_TAC `a:X` THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const k (ring_1 k) = ring_1 (laurent_field k) /\
      laurent_const k (ring_0 k) = ring_0 (laurent_field k) /\
      laurent_const k (ring_neg k (ring_1 k)) =
      ring_neg (laurent_field k) (ring_1 (laurent_field (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
                    RING_HOMOMORPHISM_NEG; RING_1];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (laurent_field k) s
        (\x:X. ring_add (laurent_field k)
          (if x = a then (v:X->(((1->num)->A)#((1->num)->A)->bool)) a
           else ring_0 (laurent_field k))
          (if x = b then ring_neg (laurent_field k) (v b)
           else ring_0 (laurent_field (k:A ring))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `x:X = a` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO];
        ALL_TAC] THEN
      ASM_CASES_TAC `x:X = b` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LNEG; RING_MUL_LID;
                   RING_MUL_LZERO; RING_ADD_LZERO; RING_NEG; RING_0];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
        CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_NEG];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_NEG; RING_ADD_RNEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN s /\
          (v:X->(((1->num)->A)#((1->num)->A)->bool)) i = v j ==> i = j`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(?i j. i IN s /\ j IN s /\ ~(i = j) /\
             (v:X->(((1->num)->A)#((1->num)->A)->bool)) i = v j)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (v:X->(((1->num)->A)#((1->num)->A)->bool)) s SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_independent (k,laurent_field k) (laurent_const k)
      (IMAGE (v:X->(((1->num)->A)#((1->num)->A)->bool)) s)` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`laurent_const (k:A ring)`; `k:A ring`;
                   `laurent_field (k:A ring)`;
                   `IMAGE (v:X->(((1->num)->A)#((1->num)->A)->bool)) s`]
      RING_INDEPENDENT_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; EXISTS_IN_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(((1->num)->A)#((1->num)->A)->bool)->A`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC
     `\i:X. (e:(((1->num)->A)#((1->num)->A)->bool)->A)
              ((v:X->(((1->num)->A)#((1->num)->A)->bool)) i)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sum (laurent_field k)
        (IMAGE (v:X->(((1->num)->A)#((1->num)->A)->bool)) s)
        (\x. ring_mul (laurent_field k)
               (laurent_const k
                  ((e:(((1->num)->A)#((1->num)->A)->bool)->A) x)) x) =
      ring_0 (laurent_field k)` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
      TRY(DISCH_THEN ACCEPT_TAC)]] THEN
  SUBGOAL_THEN
   `!x y. x IN s /\ y IN s /\
          laurent_coeffmap (k,l) (h:A->B)
            ((v:X->(((1->num)->A)#((1->num)->A)->bool)) x) =
          laurent_coeffmap (k,l) h (v y) ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(v:X->(((1->num)->A)#((1->num)->A)->bool)) x = v y` ASSUME_TAC
        THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      UNDISCH_TAC
       `!i j. i IN s /\ j IN s /\ (v:X->(((1->num)->A)#((1->num)->A)->bool)) i =
           v j ==> i = j` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (@j. j IN s /\
                 laurent_coeffmap (k,l) (h:A->B)
                   ((v:X->(((1->num)->A)#((1->num)->A)->bool)) j) =
                 laurent_coeffmap (k,l) h (v i)) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `j:X` THEN REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      UNDISCH_TAC
       `!i j. i IN s /\ j IN s /\
              laurent_coeffmap (k,l) (h:A->B)
                  ((v:X->(((1->num)->A)#((1->num)->A)->bool)) i) =
              laurent_coeffmap (k,l) h (v j) ==> i = j` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_independent (l,laurent_field l) (laurent_const l)
      (IMAGE (\i. laurent_coeffmap (k,l) (h:A->B)
                    ((v:X->(((1->num)->A)#((1->num)->A)->bool)) i)) s)`
  MP_TAC THENL
   [REWRITE_TAC[SET_RULE
     `!(f:L->M) (g:X->L) s. IMAGE (\i. f (g i)) s = IMAGE f (IMAGE g s)`] THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_RING_INDEPENDENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INDEPENDENT_FINITE; FINITE_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\y. (c:X->B) (@i. i IN s /\
          laurent_coeffmap (k,l) (h:A->B)
            ((v:X->(((1->num)->A)#((1->num)->A)->bool)) i) = y)` o
   CONJUNCT2) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q) ==> r`) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; NOT_FORALL_THM; NOT_IMP; EXISTS_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]; EXISTS_TAC `i:X` THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`laurent_field (l:B ring)`;
    `\i. laurent_coeffmap (k,l) (h:A->B)
           ((v:X->(((1->num)->A)#((1->num)->A)->bool)) i)`;
    `\y. ring_mul (laurent_field l)
           (laurent_const l ((c:X->B) (@i. i IN s /\
              laurent_coeffmap (k,l) (h:A->B)
                ((v:X->(((1->num)->A)#((1->num)->A)->bool)) i) = y))) y`;
    `s:X->bool`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th] THEN
    MATCH_MP_TAC RING_SUM_EQ) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Families independent over k stay independent over l.                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_FAMILY_INDEPENDENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (v:X->(((1->num)->A)#((1->num)->A)->bool)) s.
     field k /\ field l /\ ring_homomorphism(k,l) h /\
     (!i. i IN s ==> v i IN ring_carrier(laurent_field k)) /\
     (!t c. FINITE t /\ t SUBSET s /\ (!i. i IN t ==> c i IN ring_carrier k) /\
            ring_sum (laurent_field k) t
              (\i. ring_mul (laurent_field k) (laurent_const k (c i)) (v i)) =
            ring_0(laurent_field k)
            ==> !i. i IN t ==> c i = ring_0 k)
     ==> !t c. FINITE t /\ t SUBSET s /\
               (!i. i IN t ==> c i IN ring_carrier l) /\
               ring_sum (laurent_field l) t
                 (\i. ring_mul (laurent_field l) (laurent_const l (c i))
                        (laurent_coeffmap (k,l) h (v i))) =
               ring_0(laurent_field l)
               ==> !i. i IN t ==> c i = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`t:X->bool`; `c:X->B`] THEN STRIP_TAC THEN
  X_GEN_TAC `j:X` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(c:X->B) j = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:X->bool`;
                 `v:X->(((1->num)->A)#((1->num)->A)->bool)`; `c:X->B`]
    LCLF_REL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET]; EXISTS_TAC `j:X` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:X->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:X->bool`; `d:X->A`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for the families indexed by {i | i < n}.                         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_FAMILY_INDEPENDENT_LT = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (f:num->(((1->num)->A)#((1->num)->A)->bool)) n.
     field k /\ field l /\ ring_homomorphism(k,l) h /\
     (!i. i < n ==> f i IN ring_carrier(laurent_field k)) /\
     (!c. (!i. i < n ==> c i IN ring_carrier k) /\
          ring_sum (laurent_field k) {i | i < n}
            (\i. ring_mul (laurent_field k) (laurent_const k (c i)) (f i)) =
          ring_0(laurent_field k)
          ==> !i. i < n ==> c i = ring_0 k)
     ==> !c. (!i. i < n ==> c i IN ring_carrier l) /\
             ring_sum (laurent_field l) {i | i < n}
               (\i. ring_mul (laurent_field l) (laurent_const l (c i))
                      (laurent_coeffmap (k,l) h (f i))) =
             ring_0(laurent_field l)
             ==> !i. i < n ==> c i = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:num->B` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(c:num->B) j = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{i:num | i < n}`;
                 `f:num->(((1->num)->A)#((1->num)->A)->bool)`; `c:num->B`]
    LCLF_REL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:num->A`) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;
