(* ========================================================================= *)
(* F-vector space schemes: the uniqueness of their Hopf orders.              *)
(*                                                                           *)
(* A finite field Fq of characteristic p acts on a finite group M by         *)
(* s : K -> V -> V (each s a an endomorphism, s (a + b) x = s a x * s b x,   *)
(* s (a * b) = s a o s b and s 1 = I) commuting with the Galois action m,    *)
(* and M is the Fq-line through a point e0. For a DVR r with p irreducible   *)
(* (so e = 1), p odd and ring_char w = 0, any two comparable Hopf orders     *)
(* S SUBSET S' on M (hopf_order, hopforders.ml) are equal                    *)
(* (FVECT_HOPF_ORDER_UNIQUE). Raynaud's normal form is replaced by explicit  *)
(* eigen-pieces and Jacobi-type sums. The Teichmueller datum is a            *)
(* multiplicative chi :                                                      *)
(* Fq -> r, injective on Fq^x, with chi 0 = 0, chi 1 = 1 and                 *)
(* p | chi(a + b) - chi a - chi b.                                           *)
(*                                                                           *)
(* - Lines: the coordinate along e0 (FVECT_LINE_COORDINATE); a nontrivial    *)
(*   additive character separates Fq (ADDITIVE_CHARACTER_SEPARATES); the     *)
(*   line is its own dual group through the pairing ch(crd n * crd x)        *)
(*   (FVECT_HOPF_ORDER_PAIRING), so hopforders.ml's greatest and least Hopf  *)
(*   orders exist on M, and both are stable under the scalar automorphisms   *)
(*   s a, a nonzero (FVECT_SCALAR_AUTOMORPHISM, FVECT_HOPF_ORDER_EXTREMES).  *)
(* - Eigen-projectors: for an Fq^x-stable order the projector                *)
(*   f |-> c sum_a chi(a)^n (f o s a) keeps the order                        *)
(*   (FVECT_HOPF_ORDER_PROJECTOR) and lands in the chi^n-eigenspace          *)
(*   (FVECT_PROJECTOR_EIGEN); the projectors sum to the identity             *)
(*   (FVECT_PROJECTOR_SUM, by FVECT_CHARACTER_ORTHOGONALITY and              *)
(*   FVECT_CHARACTER_SUM); each eigen-piece is free of rank at most one over *)
(*   the PID r (FUNCTION_LINE_PID_GENERATOR,                                 *)
(*   FVECT_HOPF_ORDER_PIECE_GENERATOR).                                      *)
(* - Products of pieces: pairing the comultiplication of a piece generator   *)
(*   with two eigen-functionals (HOPF_ORDER_COMULTIPLICATION_PAIRING) gives  *)
(*   Y_j J(k,l,j) in u(r) Y_k Y_l for a Jacobi-type sum J of chi             *)
(*   (FVECT_HOPF_ORDER_PIECE_PROJECTION, _PIECE_PRODUCT, _PIECE_MUL); J is a *)
(*   binomial coefficient mod p (FVECT_JACOBI_BINOMIAL,                      *)
(*   FVECT_JACOBI_CONGRUENCE, FVECT_JACOBI_TEICHMULLER_GENERATION), and the  *)
(*   trivial case is FVECT_JACOBI_TRIVIAL.                                   *)
(* - Generation and the power relations: the digit pieces generate the       *)
(*   order (FVECT_HOPF_ORDER_GENERATOR_FAMILY, FVECT_HOPF_ORDER_GENERATION), *)
(*   their p-th powers satisfy Y_i^p = delta_i Y_(i+1) up to units with      *)
(*   delta_i | p (FVECT_HOPF_ORDER_DIGIT_POWER, _POWER_RELATION,             *)
(*   _DELTA_DIVIDES), and since e + 1 < p the profile of these relations     *)
(*   consists of units (FVECT_PROFILE_UNITS). So S and S' have the same      *)
(*   generators (FVECT_HOPF_ORDER_DECOMPOSITION), which gives S = S' for     *)
(*   Fq^x-stable orders (FVECT_HOPF_ORDER_UNIQUE_STABLE), and in general     *)
(*   through the extremes (FVECT_HOPF_ORDER_UNIQUE).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 54 of the 55 theorems of this file are kept.  *)

needs "FLT/hopforders.ml";;
needs "FLT/finite_field_characters.ml";;
needs "ANT/dedekind_struct_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Fq-lines: the coordinate, the self-pairing and the extreme orders.        *)
(* ------------------------------------------------------------------------- *)

let FVECT_LINE_COORDINATE = prove
 (`!(Fq:K ring) (M:V group) s e0.
        field Fq /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0)
        ==> (!x. x IN group_carrier M ==> s (ring_0 Fq) x = group_id M) /\
            (!a. a IN ring_carrier Fq ==> s a (group_id M) = group_id M) /\
            ?phi. (!x. x IN group_carrier M
                       ==> phi x IN ring_carrier Fq /\ s (phi x) e0 = x) /\
                  (!c. c IN ring_carrier Fq ==> phi(s c e0) = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:V. x IN group_carrier M ==> (s:K->V->V) (ring_0 Fq) x = group_id M`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(s:K->V->V) (ring_0 Fq) x` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ring_0 Fq:K`; `ring_0 Fq:K`; `x:V`] o
      check (fun th -> can (find_term ((=) `ring_add (Fq:K ring)`))
                           (concl th))) THEN
    ASM_SIMP_TAC[RING_0; RING_ADD_LZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN ring_carrier Fq ==> (s:K->V->V) a (group_id M) = group_id M`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(s:K->V->V) a (group_id M)` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:K`; `group_id M:V`; `group_id M:V`] o
      check (fun th -> can (find_term ((=) `group_mul (M:V group)`))
                       (lhs(snd(dest_imp(snd(strip_forall(concl th)))))))) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!c c':K. c IN ring_carrier Fq /\ c' IN ring_carrier Fq /\
                         (s:K->V->V) c e0 = s c' e0 ==> c = c'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?d:K. d IN ring_carrier Fq /\ ring_add Fq d c' = c`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_sub Fq c (c':K)` THEN
      ASM_SIMP_TAC[RING_SUB; ring_sub; GSYM RING_ADD_ASSOC; RING_NEG;
                   RING_ADD_LNEG; RING_ADD_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:K->V->V) d e0 = group_id M` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_LID_UNIQUE THEN EXISTS_TAC `(s:K->V->V) c' e0` THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`d:K`; `c':K`; `e0:V`] o
        check (fun th -> can (find_term ((=) `ring_add (Fq:K ring)`))
                             (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `d = ring_0 Fq:K` THENL
     [UNDISCH_TAC `ring_add Fq (d:K) c' = c` THEN
      ASM_SIMP_TAC[RING_ADD_LZERO] THEN MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~(e0:V = group_id M)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ring_inv Fq d:K`; `d:K`; `e0:V`] o
      check (fun th -> can (find_term ((=) `ring_mul (Fq:K ring)`))
                           (concl th))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  EXISTS_TAC `\x:V. @c:K. c IN ring_carrier Fq /\ x = (s:K->V->V) c e0` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `\c:K. c IN ring_carrier Fq /\ x = (s:K->V->V) c e0`
      SELECT_AX) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `c:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]]);;

let ADDITIVE_CHARACTER_SEPARATES = prove
 (`!(Fq:K ring) (w:W ring) ch b0 a a'.
        field Fq /\ field w /\
        (!a. a IN ring_carrier Fq ==> ch a IN ring_carrier w) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ch(ring_add Fq a b) = ring_mul w (ch a) (ch b)) /\
        ch(ring_0 Fq) = ring_1 w /\
        b0 IN ring_carrier Fq /\ ~(ch b0 = ring_1 w) /\
        a IN ring_carrier Fq /\ a' IN ring_carrier Fq /\
        (!c. c IN ring_carrier Fq
             ==> ch(ring_mul Fq a c) = ch(ring_mul Fq a' c))
        ==> a = a'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `a:K = a'` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = ring_mul Fq (ring_inv Fq (ring_sub Fq a a')) (b0:K)` THEN
  SUBGOAL_THEN `(c:K) IN ring_carrier Fq` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul Fq (a:K) c = ring_add Fq (ring_mul Fq a' c) b0`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    SUBGOAL_THEN `~(ring_sub Fq (a:K) a' = ring_0 Fq)` MP_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `(b0:K) IN ring_carrier Fq` THEN
    UNDISCH_TAC `(a':K) IN ring_carrier Fq` THEN
    UNDISCH_TAC `(a:K) IN ring_carrier Fq` THEN
    UNDISCH_TAC `field(Fq:K ring)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN FIELD_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:K` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(ring_mul Fq a' c:K) IN ring_carrier Fq` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `y = (ch:K->W) (ring_mul Fq a' c)` THEN
  SUBGOAL_THEN `(y:W) IN ring_carrier w /\ ~(y = ring_0 w)` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_mul Fq a' c:K`; `ring_neg Fq (ring_mul Fq a' c):K`] o
     check (fun th -> can (find_term ((=) `ring_add (Fq:K ring)`))
                          (concl th) && is_forall(concl th))) THEN
    ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`w:W ring`; `y:W`; `(ch:K->W) b0`; `ring_1 w:W`]
    INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL_RID]);;

let FVECT_PAIRING_FIELD_LEMMA = prove
 (`!(f:K ring) om th a b.
      field f /\ om IN ring_carrier f /\ th IN ring_carrier f /\
      a IN ring_carrier f /\ b IN ring_carrier f /\ ~(th = ring_0 f)
      ==> ring_mul f (ring_mul f (ring_mul f om (ring_inv f th)) a)
                     (ring_mul f b th) =
          ring_mul f om (ring_mul f a b)`,
  FIELD_TAC);;

let FVECT_HOPF_ORDER_PAIRING = prove
 (`!r w (u:A->W) (M:V group) m (Fq:K ring) s e0 z.
        field w /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        (!g a x. g IN group_carrier(galois_group(r,w) u) /\
                 a IN ring_carrier Fq /\ x IN group_carrier M
                 ==> m g (s a x) = s a (m g x)) /\
        z IN ring_carrier w /\ ring_order w z = ring_char Fq
        ==> ?m' bp.
             (!g. g IN group_carrier(galois_group(r,w) u)
                  ==> group_homomorphism (M,M) (m' g) /\
                      IMAGE (m' g) (group_carrier M) = group_carrier M) /\
             (!n x. n IN group_carrier M /\ x IN group_carrier M
                    ==> bp n x IN ring_carrier w) /\
             (!n x y. n IN group_carrier M /\ x IN group_carrier M /\
                      y IN group_carrier M
                      ==> bp n (group_mul M x y) =
                          ring_mul w (bp n x) (bp n y)) /\
             (!n n' x. n IN group_carrier M /\ n' IN group_carrier M /\
                       x IN group_carrier M
                       ==> bp (group_mul M n n') x =
                           ring_mul w (bp n x) (bp n' x)) /\
             (!n. n IN group_carrier M ==> bp n (group_id M) = ring_1 w) /\
             (!x. x IN group_carrier M ==> bp (group_id M) x = ring_1 w) /\
             (!n n'. n IN group_carrier M /\ n' IN group_carrier M /\
                     (!x. x IN group_carrier M ==> bp n x = bp n' x)
                     ==> n = n') /\
             (!x y. x IN group_carrier M /\ y IN group_carrier M /\
                    (!n. n IN group_carrier M ==> bp n x = bp n y)
                    ==> x = y) /\
             (!g n x. g IN group_carrier(galois_group(r,w) u) /\
                      n IN group_carrier M /\ x IN group_carrier M
                      ==> bp (m' g n) (m g x) = g (bp n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Fq:K ring`; `M:V group`; `s:K->V->V`; `e0:V`]
    FVECT_LINE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `crd:V->K` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`Fq:K ring`; `w:W ring`; `z:W`]
    FINITE_FIELD_NONTRIVIAL_ADDITIVE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ch:K->W` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b0:K` STRIP_ASSUME_TAC))))) THEN
  ABBREV_TAC `p = ring_char(Fq:K ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(M:V group))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\c:K. (s:K->V->V) c e0) (ring_carrier Fq)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> (crd:V->K) (group_mul M x y) = ring_add Fq (crd x) (crd y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_mul M x y = (s:K->V->V)
                  (ring_add Fq (crd x) (crd y)) e0`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(crd:V->K) (group_id M) = ring_0 Fq` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_id M = (s:K->V->V) (ring_0 Fq) e0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier Fq /\ x IN group_carrier M
          ==> (crd:V->K) ((s:K->V->V) a x) = ring_mul Fq a (crd x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(s:K->V->V) a x = s (ring_mul Fq a (crd x)) e0`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x y. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
            x IN group_carrier M /\ y IN group_carrier M /\
            (m:(W->W)->V->V) g x = m g y ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M:V group`; `M:V group`; `(m:(W->W)->V->V) g`]
      GROUP_ISOMORPHISM_EQ_EPIMORPHISM_FINITE) THEN
    ASM_SIMP_TAC[group_epimorphism] THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
        ==> (m:(W->W)->V->V) g e0 IN group_carrier M /\
            ~((crd:V->K) (m g e0) = ring_0 Fq)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_homomorphism (M,M) ((m:(W->W)->V->V) g) /\
                  IMAGE (m g) (group_carrier M) = group_carrier M`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(m:(W->W)->V->V) g e0 IN group_carrier M` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    UNDISCH_TAC `~(e0:V = group_id M)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `(m:(W->W)->V->V) g x`)) (concl th) &&
      is_forall(concl th))) THEN
    EXISTS_TAC `g:W->W` THEN ASM_SIMP_TAC[GROUP_ID] THEN
    TRANS_TAC EQ_TRANS `group_id M:V` THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `(m:(W->W)->V->V) g e0` (ASSUME
       `!x:V. x IN group_carrier M
              ==> (crd:V->K) x IN ring_carrier Fq /\ (s:K->V->V) (crd x)
                e0 = x`)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
      REWRITE_TAC[ASSUME `(crd:V->K) ((m:(W->W)->V->V) g e0) = ring_0 Fq`] THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_comb(concl th) && fst(strip_comb(concl th)) =
        `group_homomorphism:(V group#V group)->(V->V)->bool`)) THEN
      SIMP_TAC[group_homomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          x IN group_carrier M
          ==> (crd:V->K) ((m:(W->W)->V->V) g x) =
              ring_mul Fq (crd x) (crd(m g e0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(m:(W->W)->V->V) g x = (s:K->V->V) (crd x) (m g e0)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`g:W->W`; `(crd:V->K) x`; `e0:V`] o
        check (fun th -> can (term_match []
          `(m:(W->W)->V->V) g ((s:K->V->V) a x) = s a (m g x)`)
          (snd(dest_imp(snd(strip_forall(concl th))))))) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
        ==> (!y. y IN ring_carrier w /\ ring_pow w y p = ring_1 w
                 ==> g y = ring_pow w y
                       (num_of_int(cyclotomic_character w p g))) /\
            ~(ring_of_num (Fq:K ring) (num_of_int(cyclotomic_character w p g)) =
              ring_0 Fq)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `p:num`; `z:W`; `g:W->W`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `nn = num_of_int(cyclotomic_character w p (g:W->W))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow w (z:W) p = ring_1 w /\ ring_pow w z nn = ring_1 w`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:W->W) z = g (ring_1 w)` MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
        MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
        GEN_REWRITE_RULE I [ring_automorphism]) THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:W` o check (fun th ->
        can (find_term ((=) `nn:num`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]) THEN
    DISCH_TAC THEN UNDISCH_TAC `ring_order w (z:W) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_1] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  EXISTS_TAC
   `\g:W->W. (s:K->V->V)
      (ring_mul Fq (ring_of_num Fq (num_of_int(cyclotomic_character w p g)))
                   (ring_inv Fq ((crd:V->K) ((m:(W->W)->V->V) g e0))))` THEN
  EXISTS_TAC `\n x:V. (ch:K->W) (ring_mul Fq ((crd:V->K) n) (crd x))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
        ==> ring_mul Fq (ring_of_num Fq
                         (num_of_int(cyclotomic_character w p g)))
              (ring_inv Fq ((crd:V->K) ((m:(W->W)->V->V) g e0)))
            IN ring_carrier Fq /\
            ~(ring_mul Fq (ring_of_num Fq
                           (num_of_int(cyclotomic_character w p g)))
              (ring_inv Fq ((crd:V->K) ((m:(W->W)->V->V) g e0))) = ring_0 Fq)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(crd:V->K) ((m:(W->W)->V->V) g e0) IN ring_carrier Fq /\
                  ~(crd (m g e0) = ring_0 Fq) /\
                  ~(ring_of_num Fq (num_of_int(cyclotomic_character w p g)) =
                    ring_0 Fq)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_INV; FIELD_MUL_EQ_0;
                 FIELD_INV_EQ_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      can (find_term ((=) `ring_inv (Fq:K ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_mul Fq
              (ring_of_num Fq (num_of_int(cyclotomic_character w p g)))
                (ring_inv Fq ((crd:V->K) ((m:(W->W)->V->V) g e0)))`,`t:K`) THEN
    X_GEN_TAC `t:K` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:V` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:V` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    EXISTS_TAC `(s:K->V->V) (ring_inv Fq t) y` THEN
    ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL [`t:K`; `ring_inv Fq t:K`; `y:V`] (ASSUME
     `!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
              x IN group_carrier M
              ==> (s:K->V->V) (ring_mul Fq a b) x = s a (s b x)`)) THEN
    REWRITE_TAC[ASSUME `(t:K) IN ring_carrier Fq`;
                ASSUME `(y:V) IN group_carrier M`; RING_INV] THEN
    SIMP_TAC[FIELD_MUL_RINV; ASSUME `field(Fq:K ring)`;
             ASSUME `(t:K) IN ring_carrier Fq`; ASSUME `~(t:K = ring_0 Fq)`;
             ASSUME `!x:V. x IN group_carrier M
                           ==> (s:K->V->V) (ring_1 Fq) x = x`;
             ASSUME `(y:V) IN group_carrier M`] THEN
    ASM_SIMP_TAC[RING_INV];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL; GROUP_MUL];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL; GROUP_MUL];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    MAP_EVERY X_GEN_TAC [`n:V`; `n':V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(crd:V->K) n = crd n'` ASSUME_TAC THENL
   [MATCH_MP_TAC ADDITIVE_CHARACTER_SEPARATES THEN
    MAP_EVERY EXISTS_TAC [`Fq:K ring`; `w:W ring`; `ch:K->W`; `b0:K`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `c:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(s:K->V->V) c e0`) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `(s:K->V->V) (crd(n:V)) e0 = n /\ s (crd(n':V)) e0 = n'`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(crd:V->K) n = crd n'`] THEN MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(crd:V->K) x = crd y` ASSUME_TAC THENL
   [MATCH_MP_TAC ADDITIVE_CHARACTER_SEPARATES THEN
    MAP_EVERY EXISTS_TAC [`Fq:K ring`; `w:W ring`; `ch:K->W`; `b0:K`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `c:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(s:K->V->V) c e0`) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_mul Fq ((crd:V->K) x) c = ring_mul Fq c (crd x) /\
                  ring_mul Fq ((crd:V->K) y) c = ring_mul Fq c (crd y)`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `(s:K->V->V) (crd(x:V)) e0 = x /\ s (crd(y:V)) e0 = y`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(crd:V->K) x = crd y`] THEN MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:W->W`; `n:V`; `x:V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(m:(W->W)->V->V) g e0 IN group_carrier M /\
    ~((crd:V->K) (m g e0) = ring_0 Fq) /\
    (!y. y IN ring_carrier w /\ ring_pow w y p = ring_1 w
         ==> g y = ring_pow w y (num_of_int(cyclotomic_character w p g)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `th = (crd:V->K) ((m:(W->W)->V->V) g e0)` THEN
  ABBREV_TAC `nn = num_of_int(cyclotomic_character w p (g:W->W))` THEN
  SUBGOAL_THEN `(th:K) IN ring_carrier Fq` ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(crd:V->K) ((s:K->V->V)
                (ring_mul Fq (ring_of_num Fq nn) (ring_inv Fq th)) n) =
    ring_mul Fq (ring_mul Fq (ring_of_num Fq nn) (ring_inv Fq th)) (crd n) /\
    crd((m:(W->W)->V->V) g x) = ring_mul Fq (crd x) th`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match []
             `(crd:V->K) ((s:K->V->V) a x) = ring_mul Fq a (crd x)`)
            (snd(dest_imp(snd(strip_forall(concl th))))))) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_INV];
      EXPAND_TAC "th" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(crd:V->K) n IN ring_carrier Fq /\ crd x IN ring_carrier Fq`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FVECT_PAIRING_FIELD_LEMMA; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`Fq:K ring`; `w:W ring`; `ch:K->W`; `nn:num`;
                 `ring_mul Fq ((crd:V->K) n) (crd x)`]
    ADDITIVE_CHARACTER_SCALAR) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL]]);;

let FVECT_SCALAR_AUTOMORPHISM = prove
 (`!(Fq:K ring) (M:V group) s a.
        field Fq /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        a IN ring_carrier Fq /\ ~(a = ring_0 Fq)
        ==> group_automorphism M (s a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_automorphism; group_isomorphism; group_isomorphisms] THEN
  EXISTS_TAC `(s:K->V->V) (ring_inv Fq a)` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; RING_INV] THEN
  CONJ_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`ring_inv Fq a:K`; `a:K`; `x:V`] (ASSUME
     `!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
              x IN group_carrier M
              ==> (s:K->V->V) (ring_mul Fq a b) x = s a (s b x)`));
    MP_TAC(ISPECL [`a:K`; `ring_inv Fq a:K`; `x:V`] (ASSUME
     `!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
              x IN group_carrier M
              ==> (s:K->V->V) (ring_mul Fq a b) x = s a (s b x)`))] THEN
  REWRITE_TAC[ASSUME `(a:K) IN ring_carrier Fq`;
              ASSUME `(x:V) IN group_carrier M`] THEN
  SIMP_TAC[FIELD_MUL_RINV; FIELD_MUL_LINV; RING_INV; ASSUME `field(Fq:K ring)`;
           ASSUME `(a:K) IN ring_carrier Fq`; ASSUME `~(a:K = ring_0 Fq)`;
           ASSUME `!x:V. x IN group_carrier M
                         ==> (s:K->V->V) (ring_1 Fq) x = x`;
           ASSUME `(x:V) IN group_carrier M`] THEN
  MESON_TAC[]);;

let FVECT_HOPF_ORDER_EXTREMES = prove
 (`!r w (u:A->W) (M:V group) m B (Fq:K ring) s e0 z.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!g a x. g IN group_carrier(galois_group(r,w) u) /\
                 a IN ring_carrier Fq /\ x IN group_carrier M
                 ==> m g (s a x) = s a (m g x)) /\
        z IN ring_carrier w /\ ring_order w z = ring_char Fq /\
        hopf_order (r,w) u M m B
        ==> ?Smin Smax.
              hopf_order (r,w) u M m Smin /\ hopf_order (r,w) u M m Smax /\
              (!B'. hopf_order (r,w) u M m B'
                    ==> Smin SUBSET B' /\ B' SUBSET Smax) /\
              (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN Smin
                     ==> RESTRICTION (group_carrier M) (f o s a) IN Smin) /\
              (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN Smax
                     ==> RESTRICTION (group_carrier M) (f o s a) IN Smax)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(M:V group))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\c:K. (s:K->V->V) c e0) (ring_carrier Fq)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_GREATEST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Smax:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `Fq:K ring`; `s:K->V->V`; `e0:V`; `z:W`]
    FVECT_HOPF_ORDER_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':(W->W)->V->V`
   (X_CHOOSE_THEN `bp:V->V->W` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`; `M:V group`;
                 `m':(W->W)->V->V`; `bp:V->V->W`] HOPF_ORDER_LEAST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Smin:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Smin:(V->W)->bool`; `Smax:(V->W)->bool`] THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `Smin:(V->W)->bool`; `(s:K->V->V) a`]
      HOPF_ORDER_LEAST_AUTOMORPHISM);
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `Smax:(V->W)->bool`; `(s:K->V->V) a`]
      HOPF_ORDER_GREATEST_AUTOMORPHISM)] THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
         can (find_term ((=)
           `group_homomorphism:(V group#V group)->(V->V)->bool`))
             (concl th))) THEN
       ASM_SIMP_TAC[];
       MATCH_MP_TAC FVECT_SCALAR_AUTOMORPHISM THEN EXISTS_TAC `Fq:K ring` THEN
       ASM_REWRITE_TAC[];
       REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
       FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
         `(m:(W->W)->V->V) g ((s:K->V->V) a x) = s a (m g x)`)
         (snd(dest_imp(snd(strip_forall(concl th))))))) THEN
       ASM_REWRITE_TAC[]];
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `f:V->W` THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Eigen-projectors and the rank of the eigen-pieces.                        *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_FINITE_SPAN_IN_SUBRING = prove
 (`!r w (u:A->W) (N:V->bool) D (ix:J->bool) (b:J->V->W) f c.
        ring_homomorphism(r,w) u /\
        D subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN D) /\
        FINITE ix /\
        (!i. i IN ix ==> b i IN D) /\
        f IN EXTENSIONAL N /\
        (!i. i IN ix ==> c i IN ring_carrier r) /\
        (!x. x IN N
             ==> f x = ring_sum w ix (\i. ring_mul w (u(c i)) (b i x)))
        ==> f IN D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f = ring_sum (product_ring N (\x:V. w)) (ix:J->bool)
          (\i. ring_mul (product_ring N (\x. w))
                 (RESTRICTION N (\x:V. (u:A->W)(c i))) ((b:J->V->W) i))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I
                [subring_of]) THEN
    ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `N:V->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`product_ring N (\x:V. (w:W ring))`;
                   `ix:J->bool`;
                   `\i:J. ring_mul (product_ring N (\x:V. (w:W ring)))
                     (RESTRICTION N (\x:V. (u:A->W)(c i))) ((b:J->V->W) i)`]
                   RING_SUM) THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN];
    ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_RING_SUM_EVAL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION]);;

let FVECT_HOPF_ORDER_PROJECTOR = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) (s:K->V->V) chi c n f.
        ring_homomorphism (r,w) u /\ hopf_order (r,w) u M m S /\
        FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        c IN ring_carrier r /\ f IN S
        ==> RESTRICTION (group_carrier M)
             (\x. ring_mul w (u c)
                    (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                      (\a. ring_mul w (u(ring_pow r (chi a) n)) (f(s a x)))))
            IN S`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:K`,`:J`] FUNCTION_FINITE_SPAN_IN_SUBRING) THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`;
    `ring_carrier (Fq:K ring) DELETE ring_0 Fq`;
    `\a:K. RESTRICTION (group_carrier M) ((f:V->W) o (s:K->V->V) a)`;
    `\a:K. ring_mul r c (ring_pow r ((chi:K->A) a) n)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (S:(V->W)->bool)`)) THEN
  ASM_SIMP_TAC[FINITE_DELETE; RESTRICTION_IN_EXTENSIONAL; RING_MUL; RING_POW;
               IN_DELETE] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:A->W) c IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq DELETE ring_0 Fq
        ==> (u:A->W)(ring_pow r ((chi:K->A) a) n) IN ring_carrier w /\
            (f:V->W)((s:K->V->V) a x) IN ring_carrier w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
      MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                            `m:(W->W)->V->V`; `S:(V->W)->bool`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(chi:K->A) a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_DELETE]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                      RING_POW]) THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

let FVECT_PROJECTOR_EIGEN = prove
 (`!r w (u:A->W) (M:V group) (Fq:K ring) (s:K->V->V) chi c n f b x.
        ring_homomorphism (r,w) u /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        c IN ring_carrier r /\
        (!x. x IN group_carrier M ==> f x IN ring_carrier w) /\
        b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
        ==> ring_mul w (u c)
              (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                (\a. ring_mul w (u(ring_pow r (chi a) n)) (f(s a (s b x))))) =
            ring_mul w (u(ring_pow r (chi(ring_inv Fq b)) n))
              (ring_mul w (u c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r (chi a) n)) (f(s a x)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv (Fq:K ring) b IN ring_carrier Fq /\
                ~(ring_inv Fq b = ring_0 Fq) /\
                (!a. a IN ring_carrier Fq
                     ==> ring_mul Fq (ring_mul Fq a b) (ring_inv Fq b) = a /\
                         ring_mul Fq (ring_mul Fq a (ring_inv Fq b)) b = a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->W) c IN ring_carrier w /\
                (u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq b)) n)
                IN ring_carrier w /\
                (!a. a IN ring_carrier Fq
                     ==> (u:A->W)(ring_pow r ((chi:K->A) a) n) IN
                       ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) a) n))
                      ((f:V->W)((s:K->V->V) a (s b x)))) =
    ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_mul w (u(ring_pow r (chi(ring_mul Fq a (ring_inv Fq b))) n))
                      (f(s a x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\a:K. ring_mul Fq a b` THEN
    EXISTS_TAC `\a:K. ring_mul Fq a (ring_inv Fq b)` THEN
    REWRITE_TAC[IN_DELETE] THEN CONJ_TAC THEN X_GEN_TAC `a:K` THEN
    STRIP_TAC THEN
    REWRITE_TAC[MATCH_MP (ASSUME
     `!a. a IN ring_carrier Fq
          ==> ring_mul Fq (ring_mul Fq a b) (ring_inv Fq b) = a /\
              ring_mul Fq (ring_mul Fq a (ring_inv Fq b)) (b:K) = a`)
     (ASSUME `(a:K) IN ring_carrier Fq`)] THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `(s:K->V->V) (ring_mul Fq a b) x = s a (s b x)`)
      (snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_mul w ((u:A->W)(ring_pow r ((chi:K->A)
                         (ring_mul Fq a (ring_inv Fq b))) n))
                      ((f:V->W)((s:K->V->V) a x))) =
    ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq b)) n))
              (ring_mul w (u(ring_pow r (chi a) n)) (f(s a x))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                        RING_POW]) THEN
    SUBGOAL_THEN `(f:V->W)((s:K->V->V) a x) IN ring_carrier w`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`w:W ring`;
                   `(u:A->W)(ring_pow r ((chi:K->A) a) n)`;
                   `(u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq b)) n)`;
                   `(f:V->W)((s:K->V->V) a x)`]
      (RING_RULE `!w (x:W) y z. x IN ring_carrier w /\ y IN ring_carrier w /\
                                z IN ring_carrier w
                                ==> ring_mul w (ring_mul w x y) z =
                                    ring_mul w y (ring_mul w x z)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; RING_MUL; IN_DELETE]; DISCH_THEN
    SUBST1_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!w (x:W) y z. x IN ring_carrier w /\ y IN ring_carrier w /\
                  z IN ring_carrier w
                  ==> ring_mul w x (ring_mul w y z) =
                      ring_mul w y (ring_mul w x z)`) THEN
  ASM_REWRITE_TAC[RING_SUM]);;

let FVECT_CHARACTER_POW = prove
 (`!(Fq:K ring) (r:A ring) chi a n.
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ a IN ring_carrier Fq
        ==> chi(ring_pow Fq a n) = ring_pow r (chi a) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; RING_POW]);;

let FINITE_FIELD_POW_CARD_SUB_1 = prove
 (`!(Fq:K ring) a.
        field Fq /\ FINITE(ring_carrier Fq) /\
        a IN ring_carrier Fq /\ ~(a = ring_0 Fq)
        ==> ring_pow Fq a (CARD(ring_carrier Fq) - 1) = ring_1 Fq`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_ELEMENT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:K`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `CARD(ring_carrier(Fq:K ring)) = SUC(CARD(ring_carrier Fq) - 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n = SUC(n - 1)`) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow; SUC_SUB1] THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`Fq:K ring`; `a:K`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID]);;

let FVECT_CHARACTER_ORTHOGONALITY = prove
 (`!(Fq:K ring) (r:A ring) chi a.
        integral_domain r /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        a IN ring_carrier Fq /\ ~(a = ring_0 Fq)
        ==> ring_sum r {e | e < CARD(ring_carrier Fq) - 1}
                       (\e. ring_pow r (chi a) e) =
            if a = ring_1 Fq then ring_of_num r (CARD(ring_carrier Fq) - 1)
            else ring_0 r`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[RING_POW_ONE] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RING_1;
                 RING_MUL_RID; RING_OF_NUM];
    MATCH_MP_TAC RING_SUM_POW_ROOT_OF_UNITY THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `a:K`;
                     `CARD(ring_carrier(Fq:K ring)) - 1`]
        FVECT_CHARACTER_POW) THEN
      ASM_SIMP_TAC[FINITE_FIELD_POW_CARD_SUB_1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~(a:K = ring_1 Fq)` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]]]);;

let FVECT_PROJECTOR_SUM = prove
 (`!r w (u:A->W) (M:V group) (Fq:K ring) (s:K->V->V) chi c f x.
        ring_homomorphism (r,w) u /\ integral_domain r /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        (!x. x IN group_carrier M ==> f x IN ring_carrier w) /\
        x IN group_carrier M
        ==> ring_sum w {e | e < CARD(ring_carrier Fq) - 1}
              (\e. ring_mul w (u c)
                     (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                        (\a. ring_mul w (u(ring_pow r (chi a) e))
                                        (f(s a x))))) =
            f x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q1 = CARD(ring_carrier(Fq:K ring)) - 1` THEN
  SUBGOAL_THEN `FINITE(ring_carrier(Fq:K ring) DELETE ring_0 Fq)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[FINITE_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a e. a IN ring_carrier Fq DELETE ring_0 Fq
          ==> (u:A->W)(ring_pow r ((chi:K->A) a) e) IN ring_carrier w /\
              (f:V->W)((s:K->V->V) a x) IN ring_carrier w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->W) c IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_sum w {e | e < q1}
             (\e. ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) a) e))
                             ((f:V->W)((s:K->V->V) a x)))) =
    ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. if a = ring_1 Fq then ring_mul w (u(ring_of_num r q1)) (f x)
           else ring_0 w)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\e. ring_pow r ((chi:K->A) a) e`; `{e:num | e < q1}`]
      (MATCH_MP RING_HOMOMORPHISM_SUM
        (ASSUME `ring_homomorphism (r,w) (u:A->W)`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      ASM_SMT_TAC[RING_POW; IN_DELETE];
      ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `a:K`]
      FVECT_CHARACTER_ORTHOGONALITY) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  REWRITE_TAC[IN_DELETE] THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL; RING_OF_NUM] THEN
  SUBGOAL_THEN `(u:A->W)(ring_of_num r q1) IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:V->W) x IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                                      RING_OF_NUM]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[RING_MUL_LID]);;

let FUNCTION_LINE_PID_GENERATOR = prove
 (`!r w (u:A->W) (X:V->bool) P C y0 e0.
     PID r /\ field w /\ ring_monomorphism(r,w) u /\ FINITE X /\ e0 IN X /\
     (!f x. f IN P /\ x IN X ==> f x IN ring_carrier w) /\
     (!x. x IN X ==> C x IN ring_carrier w) /\
     RESTRICTION X (\x. ring_0 w) IN P /\
     (!f g. f IN P /\ g IN P
            ==> RESTRICTION X (\x. ring_add w (f x) (g x)) IN P) /\
     (!a f. a IN ring_carrier r /\ f IN P
            ==> RESTRICTION X (\x. ring_mul w (u a) (f x)) IN P) /\
     (!f. f IN P
          ==> ring_sum w X (\x. ring_mul w (C x) (f x)) IN
              IMAGE u (ring_carrier r)) /\
     y0 IN P /\ ~(y0 e0 = ring_0 w) /\
     ~(ring_sum w X (\x. ring_mul w (C x) (y0 x)) = ring_0 w) /\
     (!f x. f IN P /\ x IN X
            ==> ring_mul w (y0 e0) (f x) = ring_mul w (f e0) (y0 x))
     ==> ?y. y IN P /\ ~(y e0 = ring_0 w) /\
             !f. f IN P
                 ==> ?d. d IN ring_carrier r /\
                         !x. x IN X ==> f x = ring_mul w (u d) (y x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L = \f:V->W. ring_sum w X
              (\x. ring_mul w ((C:V->W) x) (f x))` THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(y0:V->W) e0 IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `iy = ring_inv w ((y0:V->W) e0)` THEN
  SUBGOAL_THEN `(iy:W) IN ring_carrier w /\ ring_mul w iy
                ((y0:V->W) e0) = ring_1 w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "iy" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:V->W. (L:(V->W)->W) f IN ring_carrier w` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f a. f IN P /\ a IN ring_carrier w
          ==> (L:(V->W)->W)(RESTRICTION X (\x. ring_mul w a ((f:V->W) x))) =
              ring_mul w a (L f)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "L" THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w X (\x. ring_mul w a
                    (ring_mul w ((C:V->W) x) ((f:V->W) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL [`w:W ring`; `(C:V->W) x`; `a:W`; `(f:V->W) x`]
       (RING_RULE `!w (a:W) b c. a IN ring_carrier w /\ b IN ring_carrier w /\
                                 c IN ring_carrier w
                                 ==> ring_mul w a (ring_mul w b c) =
                                     ring_mul w b (ring_mul w a c)`)) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN P /\ g IN P
          ==> (L:(V->W)->W)(RESTRICTION X (\x. ring_add w ((f:V->W) x) (g x))) =
              ring_add w (L f) (L g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "L" THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w X (\x. ring_add w (ring_mul w ((C:V->W) x) ((f:V->W) x))
                                   (ring_mul w (C x) ((g:V->W) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_ADD_LDISTRIB];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r {t | t IN ring_carrier r /\
                      ?f. f IN P /\ (u:A->W) t = (L:(V->W)->W) f}`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_0];
      EXISTS_TAC `RESTRICTION X (\x:V. ring_0 (w:W ring))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      EXPAND_TAC "L" THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL_RZERO];
      X_GEN_TAC `t:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `f:V->W` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[RING_NEG] THEN
      EXISTS_TAC `RESTRICTION X
                  (\x. ring_mul w ((u:A->W)(ring_neg r (ring_1 r)))
                                               ((f:V->W) x))` THEN
      ASM_SIMP_TAC[RING_NEG; RING_1] THEN
      SUBGOAL_THEN `(u:A->W)(ring_neg r (ring_1 r)) IN ring_carrier w`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_NEG; RING_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(u:A->W) t = (L:(V->W)->W) f`)) THEN
      FIRST_ASSUM(fun th ->
                  ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                                          RING_NEG; RING_1]) THEN
      ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
      MAP_EVERY X_GEN_TAC [`t:A`; `t':A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:V->W` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:V->W` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      EXISTS_TAC `RESTRICTION X (\x. ring_add w ((f:V->W) x) ((g:V->W) x))` THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]);
      MAP_EVERY X_GEN_TAC [`a:A`; `t:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `f:V->W` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      EXISTS_TAC `RESTRICTION X (\x. ring_mul w ((u:A->W) a) ((f:V->W) x))` THEN
      SUBGOAL_THEN `(u:A->W) a IN ring_carrier w` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])];
    ALL_TAC] THEN
  ABBREV_TAC `ly = (L:(V->W)->W) y0` THEN
  SUBGOAL_THEN
   `!f. f IN P ==> (L:(V->W)->W) f = ring_mul w
    (ring_mul w ((f:V->W) e0) iy) ly`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:V->W) e0 IN ring_carrier w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(L:(V->W)->W)(RESTRICTION X (\x. ring_mul w (ring_mul w ((f:V->W) e0) iy)
                                      ((y0:V->W) x)))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      AP_TERM_TAC THEN
      SUBGOAL_THEN `(f:V->W) x IN ring_carrier w /\ (y0:V->W) x IN
                    ring_carrier w`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul w (iy:W) (ring_mul w ((y0:V->W) e0) ((f:V->W) x))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]; ALL_TAC] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(f:V->W) IN P`) (ASSUME `(x:V) IN X`))]) o
        check (fun th -> can (find_term ((=) `(y0:V->W) e0`)) (concl th) &&
                         is_forall(concl th))) THEN
      MP_TAC(ISPECL [`w:W ring`; `iy:W`; `(f:V->W) e0`; `(y0:V->W) x`]
       (RING_RULE `!w (a:W) b c. a IN ring_carrier w /\ b IN ring_carrier w /\
                                 c IN ring_carrier w
                                 ==> ring_mul w a (ring_mul w b c) =
                                     ring_mul w (ring_mul w b a) c`)) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "ly" THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ring_mul (w:W ring) a`)) (concl th) &&
        is_forall(concl th) &&
        can (find_term (fun t -> is_var t && fst(dest_var t) = "L"))
          (concl th) &&
        not(can (find_term ((=) `ring_add (w:W ring)`)) (concl th)))) THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{t | t IN ring_carrier r /\ ?f. f IN P /\ (u:A->W) t = (L:(V->W)->W) f}` o
   CONJUNCT2 o GEN_REWRITE_RULE I [PID] o
   check (fun th -> concl th = `PID(r:A ring)`)) THEN
  ASM_REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?Y. Y IN P /\ (u:A->W) t0 = (L:(V->W)->W) Y`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t0:A` o check (fun th ->
      can (find_term ((=) `ring_divides (r:A ring) t0`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ly:W = ring_0 w) /\ ~(iy:W = ring_0 w) /\ ly IN
                ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "ly" THEN EXPAND_TAC "L" THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `ring_mul w iy ((y0:V->W) e0) = ring_1 w` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
      EXPAND_TAC "ly" THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `Y:V->W` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
  SUBGOAL_THEN `t0 = ring_0 (r:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [ring_monomorphism] o check (fun th ->
        concl th = `ring_monomorphism(r,w) (u:A->W)`)) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t1. t1 IN ring_carrier r /\ (u:A->W) t1 = ly`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y0:V->W` o check (fun th ->
      can (find_term ((=) `IMAGE (u:A->W) (ring_carrier r)`)) (concl th))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN EXPAND_TAC "ly" THEN EXPAND_TAC "L" THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (t0:A) t1` MP_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      can (find_term ((=) `ring_divides (r:A ring) t0`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `y0:V->W` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ly:W = ring_0 w)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `(u:A->W) t1 = ly`)) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t. t IN ring_carrier r /\ (u:A->W) t = (L:(V->W)->W) f`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
      can (find_term ((=) `IMAGE (u:A->W) (ring_carrier r)`)) (concl th))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN EXPAND_TAC "L" THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (t0:A) t` MP_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      can (find_term ((=) `ring_divides (r:A ring) t0`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `f:V->W` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:V->W) e0 IN ring_carrier w /\ (Y:V->W) e0 IN
                  ring_carrier w /\
                (u:A->W) d IN ring_carrier w /\ (u:A->W) t0 IN ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:V->W) e0 = ring_mul w ((u:A->W) d) ((Y:V->W) e0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`w:W ring`; `ring_mul w (iy:W) ly`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL;
                 INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    SUBGOAL_THEN `(L:(V->W)->W) f = ring_mul w
                  (ring_mul w ((f:V->W) e0) iy) ly /\
                  (L:(V->W)->W) Y = ring_mul w (ring_mul w ((Y:V->W) e0) iy) ly`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> is_var t && fst(dest_var t) = "ly"))
          (concl th) &&
        is_forall(concl th))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(L:(V->W)->W) f` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul w ((L:(V->W)->W) Y) ((u:A->W) d)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(u:A->W) t = (L:(V->W)->W) f`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(u:A->W) t0 = (L:(V->W)->W) Y`)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`w:W ring`; `(Y:V->W) e0`; `iy:W`; `ly:W`; `(u:A->W) d`]
     (RING_RULE `!w (a:W) b c e. a IN ring_carrier w /\ b IN ring_carrier w /\
                   c IN ring_carrier w /\ e IN ring_carrier w
                   ==> ring_mul w (ring_mul w (ring_mul w a b) c) e =
                       ring_mul w (ring_mul w e a) (ring_mul w b c)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:V->W) x IN ring_carrier w /\ (Y:V->W) x IN ring_carrier w /\
                (y0:V->W) x IN ring_carrier w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`w:W ring`; `(y0:V->W) e0`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul w ((y0:V->W) e0) ((f:V->W) x) = ring_mul w (f e0) (y0 x) /\
    ring_mul w ((y0:V->W) e0) ((Y:V->W) x) = ring_mul w (Y e0) (y0 x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `ring_mul w ((y0:V->W) e0)`)) (concl th) &&
      is_forall(concl th))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`w:W ring`; `(y0:V->W) e0`; `(u:A->W) d`; `(Y:V->W) x`]
   (RING_RULE `!w (a:W) b c. a IN ring_carrier w /\ b IN ring_carrier w /\
                             c IN ring_carrier w
                             ==> ring_mul w a (ring_mul w b c) =
                                 ring_mul w b (ring_mul w a c)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM_REWRITE_TAC[]]);;

let HOPF_ORDER_POINTWISE_CLOSED = prove
 (`!r w (u:A->W) (M:V group) m S f g a.
        hopf_order (r,w) u M m S /\ f IN S /\ g IN S /\ a IN ring_carrier r
        ==> RESTRICTION (group_carrier M) (\x. ring_0 w) IN S /\
            RESTRICTION (group_carrier M) (\x. ring_add w (f x) (g x)) IN S /\
            RESTRICTION (group_carrier M) (\x. ring_sub w (f x) (g x)) IN S /\
            RESTRICTION (group_carrier M) (\x. ring_mul w (f x) (g x)) IN S /\
            RESTRICTION (group_carrier M) (\x. ring_mul w (u a) (f x)) IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (S:(V->W)->bool)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> concl th =
      `(S:(V->W)->bool) subring_of product_ring (group_carrier M)
       (\x. w)`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PRODUCT_RING]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`f:V->W`; `g:V->W`] o check (fun th ->
      can (find_term ((=) `ring_add (w:W ring)`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f:V->W`; `RESTRICTION (group_carrier M) (\i. ring_neg w ((g:V->W) i))`] o
     check (fun th ->
      can (find_term ((=) `ring_add (w:W ring)`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; ring_sub];
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:V->W`; `g:V->W`] o check (fun th ->
      can (find_term ((=) `ring_mul (w:W ring)`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)`; `f:V->W`] o
     check (fun th ->
      can (find_term ((=) `ring_mul (w:W ring)`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION]]);;

let RING_SUM_BILINEAR_SWAP = prove
 (`!(w:W ring) (ix:J->bool) (ax:K->bool) g k h c.
        FINITE ix /\ FINITE ax /\ c IN ring_carrier w /\
        (!i. i IN ix ==> g i IN ring_carrier w) /\
        (!a. a IN ax ==> k a IN ring_carrier w) /\
        (!i a. i IN ix /\ a IN ax ==> h i a IN ring_carrier w)
        ==> ring_sum w ix
              (\i. ring_mul w (g i)
                     (ring_mul w c (ring_sum w ax
                                    (\a. ring_mul w (k a) (h i a))))) =
            ring_mul w c
              (ring_sum w ax
                 (\a. ring_mul w (k a)
                        (ring_sum w ix (\i. ring_mul w (g i) (h i a)))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (w:W ring) ix
      (\i:J. ring_sum w ax
        (\a:K. ring_mul w c (ring_mul w ((k:K->W) a)
                  (ring_mul w ((g:J->W) i) ((h:J->K->W) i a)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`w:W ring`; `(g:J->W) i`; `c:W`; `(k:K->W) a`;
                   `(h:J->K->W) i a`]
     (RING_RULE `!w (g:W) c k h. g IN ring_carrier w /\ c IN ring_carrier w /\
                     k IN ring_carrier w /\ h IN ring_carrier w
                     ==> ring_mul w g (ring_mul w c (ring_mul w k h)) =
                         ring_mul w c (ring_mul w k (ring_mul w g h))`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUM];
                  DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[]);;

let FVECT_HOPF_ORDER_PIECE_GENERATOR = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s e0 chi c n.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r
        ==> ?Y. Y IN S /\ Y(group_id M) = ring_0 w /\
                (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                       x IN group_carrier M
                       ==> Y(s b x) = ring_mul w
                         (u(ring_pow r (chi b) n)) (Y x)) /\
                ~(Y e0 = ring_0 w) /\
                !f. f IN S /\ f(group_id M) = ring_0 w /\
                    (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                           x IN group_carrier M
                           ==> f(s b x) = ring_mul w
                             (u(ring_pow r (chi b) n)) (f x))
                    ==> ?d. d IN ring_carrier r /\
                            !x. x IN group_carrier M
                                ==> f x = ring_mul w (u d) (Y x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Fq:K ring`; `M:V group`; `s:K->V->V`; `e0:V`]
    FVECT_LINE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `crd:V->K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FINITE(group_carrier(M:V group))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\c:K. (s:K->V->V) c e0) (ring_carrier Fq)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W) /\ integral_domain r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 r) /\ ~((u:A->W) c = ring_0 w) /\
                (u:A->W) c IN ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_mul (r:A ring) c
                     (ring_of_num r (CARD(ring_carrier(Fq:K ring)) - 1)) =
                   ring_1 r` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_NUM] THEN
      ASM_SMT_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
      DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
                  REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
      DISCH_TAC THEN UNDISCH_TAC `~(c:A = ring_0 r)` THEN REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
        [ring_monomorphism] o check (fun th ->
          concl th = `ring_monomorphism(r,w) (u:A->W)`)) THEN
      ASM_REWRITE_TAC[RING_0];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f x. f IN S /\ x IN group_carrier M ==> (f:V->W) x IN
                ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`]
    HOPF_ORDER_DUAL_BASIS_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `NN = CARD(group_carrier(M:V group))` THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:num->V->W` (X_CHOOSE_THEN `C:V->num->W`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `PP = \f:V->W. RESTRICTION (group_carrier M)
           (\x. ring_mul w ((u:A->W) c)
                  (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                     (\a. ring_mul w (u(ring_pow r
                                        ((chi:K->A)(ring_inv Fq a)) n))
                                     (f((s:K->V->V) a x)))))` THEN
  SUBGOAL_THEN `!f. f IN S ==> (PP:(V->W)->V->W) f IN S` ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN EXPAND_TAC "PP" THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
      `S:(V->W)->bool`; `Fq:K ring`; `s:K->V->V`;
      `\a:K. (chi:K->A)(ring_inv Fq a)`; `c:A`; `n:num`; `f:V->W`]
     FVECT_HOPF_ORDER_PROJECTOR)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
          ==> (chi:K->A)(ring_inv Fq (ring_mul Fq a b)) =
              ring_mul r (chi(ring_inv Fq a)) (chi(ring_inv Fq b))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_INV_MUL; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f b x. (!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w) /\
            b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
            ==> (PP:(V->W)->V->W) f ((s:K->V->V) b x) =
                ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) b) n)) (PP f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "PP" THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`; `Fq:K ring`;
      `s:K->V->V`; `\a:K. (chi:K->A)(ring_inv Fq a)`; `c:A`; `n:num`;
      `f:V->W`; `b:K`; `x:V`]
     FVECT_PROJECTOR_EIGEN)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
                    ==> (m:(W->W)->V->V) g (group_id M) = group_id M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!f
                x. (!x. x IN group_carrier M ==> (f:V->W) x IN
                    ring_carrier w) /\
                      x IN group_carrier M
                      ==> (PP:(V->W)->V->W) f x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "PP" THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = \f:V->W. RESTRICTION (group_carrier M)
          (\x. ring_sub w ((PP:(V->W)->V->W) f x) (PP f (group_id M)))` THEN
  SUBGOAL_THEN `!f. f IN S ==> (Q:(V->W)->V->W) f IN S` ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(PP:(V->W)->V->W) f IN S` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`;
                   `(PP:(V->W)->V->W) f`] HOPF_ORDER_COUNIT) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`;
                   `(PP:(V->W)->V->W) f`;
                   `RESTRICTION (group_carrier M) (\x:V. (u:A->W) d)`;
                   `d:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [hopf_order] o check (fun th -> concl th =
        `hopf_order (r,w) (u:A->W) (M:V group) m (S:(V->W)->bool)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "Q" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. (!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w)
        ==> (Q:(V->W)->V->W) f (group_id M) = ring_0 w /\
            (!x. x IN group_carrier M ==> Q f x IN ring_carrier w) /\
            (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                   x IN group_carrier M
                   ==> Q f ((s:K->V->V) b x) =
                       ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) b) n))
                                  (Q f x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(PP:(V->W)->V->W) f (group_id M) IN ring_carrier w`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
    EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID; RING_SUB_REFL; RING_SUB] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(u:A->W)(ring_pow r ((chi:K->A) b) n) IN ring_carrier w /\
                  (PP:(V->W)->V->W) f x IN ring_carrier w`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_LDISTRIB] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(s:K->V->V) b (group_id M) = group_id M` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:V->W`; `b:K`; `group_id M:V`] (ASSUME
     `!f b x. (!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w) /\
              b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
              ==> (PP:(V->W)->V->W) f ((s:K->V->V) b x) =
                  ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) b) n))
                    (PP f x)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(s:K->V->V) b (group_id M) = group_id M`] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier M
        ==> ring_sum w {i | i < NN}
              (\i. ring_mul w ((C:V->num->W) e0 i)
                              ((PP:(V->W)->V->W) ((bs:num->V->W) i) z)) =
            ring_mul w ((u:A->W) c)
              (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                 (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                        (if e0 = (s:K->V->V) a z then ring_1 w else ring_0 w)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {i | i < NN}
        (\i. ring_mul w ((C:V->num->W) e0 i)
              (ring_mul w ((u:A->W) c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                                  ((bs:num->V->W) i ((s:K->V->V) a z))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXPAND_TAC "PP" THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_BILINEAR_SWAP o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_DELETE; IN_ELIM_THM; IN_DELETE] THEN
      REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW; RING_INV];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `a:K` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `ring_1 (w:W ring)`)) (concl th) &&
      can (find_term ((=) `bs:num->V->W`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_mul w ((u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
             (if e0 = (s:K->V->V) a e0 then ring_1 w else ring_0
              w)) = ring_1 w /\
    ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_mul w ((u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
             (if e0 = (s:K->V->V) a (group_id M) then ring_1 w else ring_0 w)) =
    ring_0 w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!a. a IN ring_carrier Fq DELETE ring_0 Fq
          ==> (u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq a)) n) IN
            ring_carrier w`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW; RING_INV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
          (\a:K. if a = ring_1 Fq then ring_1 w else ring_0 (w:W ring))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `e0 = (s:K->V->V) a e0 <=> a = ring_1 Fq` SUBST1_TAC THENL
         [RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN EQ_TAC THENL
           [DISCH_TAC THEN
            TRANS_TAC EQ_TRANS `(crd:V->K) ((s:K->V->V) a e0)` THEN
            CONJ_TAC THENL
             [CONV_TAC SYM_CONV THEN
              MATCH_MP_TAC(ASSUME
               `!c. c IN ring_carrier Fq ==>
                (crd:V->K)((s:K->V->V) c e0) = c`) THEN
              ASM_REWRITE_TAC[];
              FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
                concl th = `e0 = (s:K->V->V) a e0`)) THEN
              SUBGOAL_THEN `(s:K->V->V) (ring_1 Fq) e0 = e0`
               (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th])
              THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
              MATCH_MP_TAC(ASSUME
               `!c. c IN ring_carrier Fq ==>
                (crd:V->K)((s:K->V->V) c e0) = c`) THEN
              REWRITE_TAC[RING_1]];
            DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        COND_CASES_TAC THENL
         [ASM_REWRITE_TAC[RING_INV_1; RING_POW_ONE; RING_MUL_RID] THEN
          FIRST_ASSUM(fun th ->
                      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
          SIMP_TAC[RING_MUL_LID; RING_1];
          MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[]];
        REWRITE_TAC[RING_SUM_DELTA; IN_DELETE; RING_1] THEN
        ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(e0 = (s:K->V->V) a (group_id M))`
        (fun th -> REWRITE_TAC[th]) THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i0. i0 < NN /\ ~((Q:(V->W)->V->W) ((bs:num->V->W) i0) e0 = ring_0 w)`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    UNDISCH_TAC `~((u:A->W) c = ring_0 w)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i. i < NN
          ==> (!x. x IN group_carrier M ==> (bs:num->V->W) i x IN
               ring_carrier w) /\
              (PP:(V->W)->V->W) (bs i) e0 IN ring_carrier w /\
              (PP:(V->W)->V->W) (bs i) (group_id M) IN ring_carrier w /\
              (C:V->num->W) e0 i IN ring_carrier w`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `!x. x IN group_carrier M ==> (bs:num->V->W) i x IN
                    ring_carrier w`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {i | i < NN}
        (\i. ring_mul w ((C:V->num->W) e0 i)
                        ((Q:(V->W)->V->W) ((bs:num->V->W) i) e0))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sub w
        (ring_sum w {i | i < NN}
          (\i. ring_mul w ((C:V->num->W) e0 i)
                          ((PP:(V->W)->V->W) ((bs:num->V->W) i) e0)))
        (ring_sum w {i | i < NN}
          (\i. ring_mul w ((C:V->num->W) e0 i)
                          ((PP:(V->W)->V->W) ((bs:num->V->W) i)
                           (group_id M))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_ID] THEN
      ASM_REWRITE_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_SUB_RZERO];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXPAND_TAC "Q" THEN ASM_SIMP_TAC[RESTRICTION; RING_SUB_LDISTRIB];
    ALL_TAC] THEN
  ABBREV_TAC `y0 = (Q:(V->W)->V->W) ((bs:num->V->W) i0)` THEN
  SUBGOAL_THEN
   `y0 IN S /\ (y0:V->W) (group_id M) = ring_0 w /\
    (!x. x IN group_carrier M ==> y0 x IN ring_carrier w) /\
    (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
           ==> y0((s:K->V->V) b x) =
               ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) b) n)) (y0 x))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN
    SUBGOAL_THEN `(bs:num->V->W) i0 IN S` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `(bs:num->V->W) i0` (ASSUME
     `!f. (!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w)
          ==> (Q:(V->W)->V->W) f (group_id M) = ring_0 w /\
              (!x. x IN group_carrier M ==> Q f x IN ring_carrier w) /\
              (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                     x IN group_carrier M
                     ==> Q f ((s:K->V->V) b x) =
                         ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) b) n))
                                    (Q f x))`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i1. i1 < NN /\
         ~(ring_sum w (group_carrier M)
             (\x. ring_mul w ((C:V->num->W) x i1) ((y0:V->W) x)) = ring_0 w)`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    UNDISCH_TAC `~((y0:V->W) e0 = ring_0 w)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y0:V->W`; `e0:V`] o check (fun th ->
      can (find_term (aconv `{k:num | k < NN}`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`;
    `{f | f IN S /\ (f:V->W)(group_id M) = ring_0 w /\
          (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                 x IN group_carrier M
                 ==> f((s:K->V->V) b x) =
                     ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) b)
                                          n)) (f x))}`;
    `\x:V. (C:V->num->W) x i1`; `y0:V->W`; `e0:V`]
   FUNCTION_LINE_PID_GENERATOR) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(!a. a IN ring_carrier r ==> (u:A->W) a IN ring_carrier w) /\
                (!b. b IN ring_carrier Fq
                     ==> (u:A->W)(ring_pow r ((chi:K->A) b) n) IN
                       ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]; ALL_TAC] THEN
  MAP_EVERY (fun t -> CONJ_TAC THENL [t; ALL_TAC])
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `y0:V->W`; `y0:V->W`;
                   `ring_0 r:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
    ASM_SIMP_TAC[RING_0; RESTRICTION; GROUP_ID; RING_MUL_RZERO];
    MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `f:V->W`; `g:V->W`;
                   `ring_0 r:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
    ASM_SIMP_TAC[RING_0; RESTRICTION; GROUP_ID; RING_ADD_LZERO; RING_0] THEN
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(GSYM RING_ADD_LDISTRIB) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:V->W`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `f:V->W`; `f:V->W`;
                   `a:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID; RING_MUL_RZERO] THEN
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `(u:A->W) a`;
                   `(u:A->W)(ring_pow r ((chi:K->A) b) n)`; `(f:V->W) x`]
     (RING_RULE `!w (a:W) b c. a IN ring_carrier w /\ b IN ring_carrier w /\
                               c IN ring_carrier w
                               ==> ring_mul w a (ring_mul w b c) =
                                   ring_mul w b (ring_mul w a c)`)) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`f:V->W`; `x:V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(crd:V->K) x IN ring_carrier Fq /\ (s:K->V->V) (crd x) e0 = x`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ccf = (crd:V->K) x` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `(s:K->V->V) ccf e0 = x`)) THEN
  SUBGOAL_THEN `(f:V->W) e0 IN ring_carrier w /\ (y0:V->W) e0 IN ring_carrier w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `ccf = ring_0 Fq:K` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`w:W ring`; `(y0:V->W) e0`;
                 `(u:A->W)(ring_pow r ((chi:K->A) ccf) n)`; `(f:V->W) e0`]
   (RING_RULE `!w (a:W) b c. a IN ring_carrier w /\ b IN ring_carrier w /\
                             c IN ring_carrier w
                             ==> ring_mul w a (ring_mul w b c) =
                                 ring_mul w c (ring_mul w b a)`)) THEN
  ASM_SIMP_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

let RING_SUM_DOUBLE_FACTOR = prove
 (`!(w:W ring) (ix:P->bool) (jx:Q->bool) (kx:R->bool) al be aaf bbf.
        FINITE ix /\ FINITE jx /\ FINITE kx /\
        (!i. i IN ix ==> al i IN ring_carrier w) /\
        (!j. j IN jx ==> be j IN ring_carrier w) /\
        (!k i. k IN kx /\ i IN ix ==> aaf k i IN ring_carrier w) /\
        (!k j. k IN kx /\ j IN jx ==> bbf k j IN ring_carrier w)
        ==> ring_sum w ix
              (\i. ring_sum w jx
                 (\j. ring_mul w (ring_mul w (al i) (be j))
                        (ring_sum w kx (\k. ring_mul w (aaf k i) (bbf k j))))) =
            ring_sum w kx
              (\k. ring_mul w (ring_sum w ix (\i. ring_mul w (al i) (aaf k i)))
                              (ring_sum w jx (\j. ring_mul w (be j)
                                              (bbf k j))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w ix
      (\i:P. ring_sum w jx
         (\j:Q. ring_sum w kx
            (\k:R. ring_mul w (ring_mul w ((al:P->W) i) ((aaf:R->P->W) k i))
                              (ring_mul w ((be:Q->W) j)
                               ((bbf:R->Q->W) k j)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:Q` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:R` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`w:W ring`; `(al:P->W) i`; `(be:Q->W) j`;
                   `(aaf:R->P->W) k i`; `(bbf:R->Q->W) k j`]
     (RING_RULE `!w (a:W) b c d. a IN ring_carrier w /\ b IN ring_carrier w /\
                   c IN ring_carrier w /\ d IN ring_carrier w
                   ==> ring_mul w (ring_mul w a b) (ring_mul w c d) =
                       ring_mul w (ring_mul w a c) (ring_mul w b d)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w ix
      (\i:P. ring_sum w kx
         (\k:R. ring_sum w jx
            (\j:Q. ring_mul w (ring_mul w ((al:P->W) i) ((aaf:R->P->W) k i))
                              (ring_mul w ((be:Q->W) j)
                               ((bbf:R->Q->W) k j)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:R` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[]);;

let HOPF_ORDER_COMULTIPLICATION_PAIRING = prove
 (`!r w (u:A->W) (M:V group) m S (ix:P->bool) al p (jx:Q->bool) be q a1 a2 f.
        field w /\ ring_homomorphism (r,w) u /\ hopf_order (r,w) u M m S /\
        FINITE ix /\ FINITE jx /\
        (!i. i IN ix ==> al i IN ring_carrier w /\ p i IN group_carrier M) /\
        (!j. j IN jx ==> be j IN ring_carrier w /\ q j IN group_carrier M) /\
        a1 IN ring_carrier w /\ a2 IN ring_carrier w /\
        (!g. g IN S
             ==> ?d. d IN ring_carrier r /\
                     ring_sum w ix (\i. ring_mul w (al i) (g(p i))) =
                     ring_mul w (u d) a1) /\
        (!g. g IN S
             ==> ?d. d IN ring_carrier r /\
                     ring_sum w jx (\j. ring_mul w (be j) (g(q j))) =
                     ring_mul w (u d) a2) /\
        f IN S
        ==> ?d. d IN ring_carrier r /\
                ring_sum w ix
                  (\i. ring_sum w jx
                     (\j. ring_mul w (ring_mul w (al i) (be j))
                                     (f(group_mul M (p i) (q j))))) =
                ring_mul w (u d) (ring_mul w a1 a2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (S:(V->W)->bool)`)) THEN
  SUBGOAL_THEN `!g x. g IN S /\ x IN group_carrier M
                      ==> (g:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_mul (M:V group)`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_exists(rand c)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nk:num` (X_CHOOSE_THEN `f1:num->V->W`
    (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!k. k < nk
        ==> ?d1 d2. d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
                    ring_sum w (ix:P->bool)
                      (\i. ring_mul w ((al:P->W) i)
                       ((f1:num->V->W) k ((p:P->V) i))) =
                    ring_mul w ((u:A->W) d1) a1 /\
                    ring_sum w (jx:Q->bool)
                      (\j. ring_mul w ((be:Q->W) j)
                       ((f2:num->V->W) k ((q:Q->V) j))) =
                    ring_mul w (u d2) a2`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f1:num->V->W) k` o check (fun th ->
      can (find_term ((=) `a1:W`)) (concl th) && is_forall(concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f2:num->V->W) k` o check (fun th ->
      can (find_term ((=) `a2:W`)) (concl th) && is_forall(concl th))) THEN
    ASM_SIMP_TAC[] THEN SMT_TAC[];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:num->A` (X_CHOOSE_THEN `d2:num->A`
      STRIP_ASSUME_TAC))] THEN
  EXISTS_TAC `ring_sum r {k | k < nk}
                (\k. ring_mul r ((d1:num->A) k) ((d2:num->A) k))` THEN
  REWRITE_TAC[RING_SUM] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w ix
      (\i:P. ring_sum w jx
        (\j:Q. ring_mul w (ring_mul w ((al:P->W) i) ((be:Q->W) j))
          (ring_sum w {k | k < nk}
             (\k. ring_mul w ((f1:num->V->W) k ((p:P->V) i))
                             ((f2:num->V->W) k ((q:Q->V) j))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:Q` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DOUBLE_FACTOR o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {k | k < nk}
      (\k. ring_mul w ((u:A->W)(ring_mul r ((d1:num->A) k) ((d2:num->A) k)))
                      (ring_mul w a1 a2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    SUBGOAL_THEN `(u:A->W)((d1:num->A) k) IN ring_carrier w /\
                  (u:A->W)((d2:num->A) k) IN ring_carrier w`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`w:W ring`; `(u:A->W)((d1:num->A) k)`; `a1:W`;
                   `(u:A->W)((d2:num->A) k)`; `a2:W`]
     (RING_RULE `!w (a:W) b c d. a IN ring_carrier w /\ b IN ring_carrier w /\
                   c IN ring_carrier w /\ d IN ring_carrier w
                   ==> ring_mul w (ring_mul w a b) (ring_mul w c d) =
                       ring_mul w (ring_mul w a c) (ring_mul w b d)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\k:num. ring_mul r ((d1:num->A) k) ((d2:num->A) k)`;
                 `{k:num | k < nk}`]
    (MATCH_MP RING_HOMOMORPHISM_SUM
      (ASSUME `ring_homomorphism (r,w) (u:A->W)`))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; o_DEF]);;

let FVECT_CHARACTER_SUM = prove
 (`!(Fq:K ring) (r:A ring) chi n.
        integral_domain r /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b)
        ==> ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                       (\a. ring_pow r (chi a) n) =
            if (CARD(ring_carrier Fq) - 1) divides n
            then ring_of_num r (CARD(ring_carrier Fq) - 1) else ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(CARD(ring_carrier(Fq:K ring)) - 1 = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(q = 0) /\ ~(q = 1) ==> ~(q - 1 = 0)`) THEN
    ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY] THEN
    ASM_MESON_TAC[HAS_SIZE; TRIVIAL_RING_HAS_SIZE_1; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ABBREV_TAC `q1 = CARD(ring_carrier(Fq:K ring)) - 1` THEN
  SUBGOAL_THEN `~(g0:K = ring_0 Fq)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `g0:K`; `q1:num`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. ring_pow Fq (g0:K) e IN ring_carrier Fq /\
                    ~(ring_pow Fq g0 e = ring_0 Fq)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier Fq DELETE ring_0 Fq =
    IMAGE (\e. ring_pow Fq (g0:K) e) {e | e < q1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:K` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check (fun th ->
        can (find_term ((=) `ring_pow (Fq:K ring) g0`)) (concl th) &&
        is_forall(concl th) && is_imp(snd(strip_forall(concl th))))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:num` MP_TAC) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `e MOD q1` THEN
      MP_TAC(ISPECL [`Fq:K ring`; `g0:K`; `e:num`] RING_POW_MOD_ORDER) THEN
      ASM_SIMP_TAC[MOD_LT_EQ];
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`e:num`; `e':num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `g0:K`; `e:num`; `e':num`] RING_POW_EQ) THEN
    ASM_SIMP_TAC[FIELD_REGULAR; CONG; MOD_LT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `!e. ring_pow r ((chi:K->A)(ring_pow Fq g0 e)) n =
        ring_pow r (ring_pow r (chi g0) n) e`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `g0:K`; `e:num`]
      FVECT_CHARACTER_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r ((chi:K->A) g0) n = chi(ring_pow Fq g0 n)` ASSUME_TAC
  THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FVECT_CHARACTER_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `ring_pow Fq (g0:K) n = ring_1 Fq` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_POW_ONE] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RING_1;
                 RING_MUL_RID; RING_OF_NUM];
    MATCH_MP_TAC RING_SUM_POW_ROOT_OF_UNITY THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_pow Fq (g0:K) n IN ring_carrier Fq /\
                  ~(ring_pow Fq (g0:K) n = ring_0 Fq)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`;
                     `ring_pow Fq (g0:K) n`; `q1:num`] FVECT_CHARACTER_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
      SUBGOAL_THEN `ring_pow Fq (g0:K) q1 = ring_1 Fq` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RING_POW_ONE];
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_pow Fq (g0:K) n = ring_1 Fq` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
        ASM_SIMP_TAC[RING_POW_EQ_1]]]]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility, Jacobi-type sums and products of pieces.                    *)
(* ------------------------------------------------------------------------- *)

let RING_DIVIDES_RING_SUM = prove
 (`!r (t:A) s (f:K->A).
        FINITE s /\ t IN ring_carrier r /\
        (!i. i IN s ==> ring_divides r t (f i))
        ==> ring_divides r t (ring_sum r s f)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; RING_DIVIDES_0; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_SIMP_TAC[]);;

let RING_DIVIDES_POW_SUB = prove
 (`!r (t:A) x y n.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_divides r t (ring_sub r x y)
        ==> ring_divides r t (ring_sub r (ring_pow r x n) (ring_pow r y n))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ring_pow] THEN
    SIMP_TAC[RING_SUB_REFL; RING_1; RING_DIVIDES_0] THEN
    ASM_MESON_TAC[ring_divides];
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_sub r x (y:A)` THEN
    ASM_SIMP_TAC[RING_DIVIDES_SUB_POW]]);;

let RING_DIVIDES_POW_SUB_SQUARE = prove
 (`!r (x:A) y n m.
        x IN ring_carrier r /\ y IN ring_carrier r /\ ~(n = 0) /\
        ring_divides r (ring_of_num r n) (ring_sub r x y)
        ==> ring_divides r (ring_pow r (ring_of_num r n) 2)
              (ring_sub r (ring_pow r x (n * m)) (ring_pow r y (n * m)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = ring_of_num r n:A` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (ring_pow r t 2)
      (ring_sub r (ring_pow r x n) (ring_pow r (y:A) n))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ring_divides] o check (fun th ->
      concl th = `ring_divides r (t:A) (ring_sub r x y)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `x = ring_add r (ring_mul r t z) (y:A)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_sub r x y = ring_mul r t (z:A)`)) THEN
    MATCH_MP_TAC(RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                            ==> x = ring_add r (ring_sub r x y) y`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
    ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_MUL] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM; binom; ring_pow; SUB_0;
               RING_MUL_LID; RING_OF_NUM_1; RING_1] THEN
    W(fun (asl,w) ->
    let tm = rand w in
    let a = lhand(lhand tm) and b = rand(lhand tm) in
    MP_TAC(ISPECL [`r:A ring`; a; b]
      (RING_RULE `!r (a:A) b. a IN ring_carrier r /\ b IN ring_carrier r
                   ==> ring_sub r (ring_add r a b) a = b`))) THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_RING_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_POW; IN_NUMSEG] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[BINOM_1] THEN ASM_SIMP_TAC[RING_POW_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:A`; `z:A`; `ring_pow r (y:A) (n - 1)`]
     (RING_RULE `!r (t:A) z w. t IN ring_carrier r /\ z IN ring_carrier r /\
                    w IN ring_carrier r
                    ==> ring_mul r t (ring_mul r (ring_mul r t z) w) =
                        ring_mul r (ring_pow r t 2) (ring_mul r z w)`)) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_POW; RING_MUL];
    SUBGOAL_THEN `ring_pow r (t:A) k = ring_mul r (ring_pow r t 2)
                  (ring_pow r t (k - 2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN REWRITE_TAC[RING_OF_NUM] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_POW; RING_DIVIDES_REFL]];
    ASM_SIMP_TAC[GSYM RING_POW_POW] THEN MATCH_MP_TAC RING_DIVIDES_POW_SUB THEN
    ASM_SIMP_TAC[RING_POW]]);;

let FVECT_CHARACTER_INV_POW = prove
 (`!(Fq:K ring) (r:A ring) chi a k.
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        a IN ring_carrier Fq /\ ~(a = ring_0 Fq)
        ==> ring_pow r (chi(ring_inv Fq a)) k =
            ring_pow r (chi a) ((CARD(ring_carrier Fq) - 2) * k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(Fq:K ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(q = 0) /\ ~(q = 1) ==> 2 <= q`) THEN
    ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY] THEN
    ASM_MESON_TAC[HAS_SIZE; TRIVIAL_RING_HAS_SIZE_1; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv Fq a = ring_pow Fq (a:K) (CARD(ring_carrier Fq) - 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`Fq:K ring`; `a:K`] FINITE_FIELD_POW_CARD_SUB_1) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `CARD(ring_carrier(Fq:K ring)) - 1 =
                  SUC(CARD(ring_carrier Fq) - 2)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `a:K`;
                 `CARD(ring_carrier(Fq:K ring)) - 2`] FVECT_CHARACTER_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW]);;

let FVECT_JACOBI_BINOMIAL = prove
 (`!(Fq:K ring) (r:A ring) chi k l N t0.
        integral_domain r /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        t0 <= N /\
        (!t. t <= N
             ==> ((CARD(ring_carrier Fq) - 1) divides
                    ((CARD(ring_carrier Fq) - 2) * k + t) /\
                  (CARD(ring_carrier Fq) - 1) divides
                    ((CARD(ring_carrier Fq) - 2) * l + (N - t)) <=>
                  t = t0))
        ==> ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
              (\a. ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                 (\b. ring_mul r
                        (ring_mul r (ring_pow r (chi(ring_inv Fq a)) k)
                                    (ring_pow r (chi(ring_inv Fq b)) l))
                        (ring_pow r (ring_add r (chi a) (chi b)) N))) =
            ring_mul r (ring_of_num r (binom(N,t0)))
              (ring_mul r (ring_of_num r (CARD(ring_carrier Fq) - 1))
                          (ring_of_num r (CARD(ring_carrier Fq) - 1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq DELETE ring_0 Fq
        ==> (chi:K->A) a IN ring_carrier r /\
            chi(ring_inv Fq a) IN ring_carrier r`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
      (\a. ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
         (\b. ring_mul r
                (ring_mul r (ring_pow r ((chi:K->A)(ring_inv Fq a)) k)
                            (ring_pow r (chi(ring_inv Fq b)) l))
                (ring_sum r (0..N)
                   (\t. ring_mul r
                         (ring_mul r (ring_of_num r (binom(N,t)))
                                     (ring_pow r (chi a) t))
                         (ring_pow r (chi b) (N - t))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_BINOMIAL_THEOREM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DOUBLE_FACTOR o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; RING_POW; RING_MUL; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!t m. ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
            (\a. ring_mul r (ring_pow r ((chi:K->A)(ring_inv Fq a)) m)
                            (ring_pow r (chi a) t)) =
          if (CARD(ring_carrier Fq) - 1) divides
               ((CARD(ring_carrier Fq) - 2) * m + t)
          then ring_of_num r (CARD(ring_carrier Fq) - 1) else ring_0 r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
        (\a. ring_pow r ((chi:K->A) a)
               ((CARD(ring_carrier Fq) - 2) * m + t))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN
      REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `a:K`; `m:num`]
        FVECT_CHARACTER_INV_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_POW_ADD];
      MATCH_MP_TAC FVECT_CHARACTER_SUM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (0..N)
      (\t. if t = t0
           then ring_mul r (ring_of_num r (binom(N,t0)))
                  (ring_mul r (ring_of_num r
                               (CARD(ring_carrier(Fq:K ring)) - 1))
                              (ring_of_num r (CARD(ring_carrier Fq) - 1)))
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
        (\a. ring_mul r (ring_pow r ((chi:K->A)(ring_inv Fq a)) k)
               (ring_mul r (ring_of_num r (binom (N,t)))
                (ring_pow r (chi a) t))) =
      ring_mul r (ring_of_num r (binom (N,t)))
        (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
          (\a. ring_mul r (ring_pow r (chi(ring_inv Fq a)) k)
                          (ring_pow r (chi a) t)))`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_DELETE; RING_OF_NUM; RING_MUL; RING_POW];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `ring_pow r ((chi:K->A)(ring_inv Fq a)) k`;
                     `ring_of_num r (binom(N,t)):A`;
                     `ring_pow r ((chi:K->A) a) t`]
       (RING_RULE `!r (x:A) y z. x IN ring_carrier r /\ y IN ring_carrier r /\
                       z IN ring_carrier r
                       ==> ring_mul r x (ring_mul r y z) =
                           ring_mul r y (ring_mul r x z)`)) THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      can (find_term ((=) `t0:num`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `t:num = t0` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM];
      DISCH_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_OF_NUM; RING_0;
                   RING_MUL] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && is_conj(dest_neg(concl th)))) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]]);;

let FVECT_HOPF_ORDER_PIECE_PROJECTION = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s chi c n g.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        c IN ring_carrier r /\ g IN S
        ==> RESTRICTION (group_carrier M)
              (\x. ring_sub w
                    (ring_mul w (u c)
                      (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                        (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq a)) n))
                                        (g(s a x)))))
                    (ring_mul w (u c)
                      (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                        (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq a)) n))
                                        (g(s a (group_id M))))))) IN S /\
            (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                   x IN group_carrier M
                   ==> ring_sub w
                        (ring_mul w (u c)
                          (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                            (\a. ring_mul w (u(ring_pow r
                                               (chi(ring_inv Fq a)) n))
                                            (g(s a (s b x))))))
                        (ring_mul w (u c)
                          (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                            (\a. ring_mul w (u(ring_pow r
                                               (chi(ring_inv Fq a)) n))
                                            (g(s a (group_id M)))))) =
                       ring_mul w (u(ring_pow r (chi b) n))
                        (ring_sub w
                          (ring_mul w (u c)
                            (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                              (\a. ring_mul w (u(ring_pow r
                                                 (chi(ring_inv Fq a)) n))
                                              (g(s a x)))))
                          (ring_mul w (u c)
                            (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                              (\a. ring_mul w (u(ring_pow r
                                                 (chi(ring_inv Fq a)) n))
                                              (g(s a (group_id M))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism] o
    check (fun th -> concl th = `ring_monomorphism(r,w) (u:A->W)`)) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier Fq
                    ==> (s:K->V->V) a (group_id M) = group_id M`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:K`; `group_id M:V`; `group_id M:V`] (ASSUME
     `!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
              y IN group_carrier M
              ==> (s:K->V->V) a (group_mul M x y) = group_mul M (s a x)
                (s a y)`)) THEN
    REWRITE_TAC[GROUP_ID; ASSUME `(a:K) IN ring_carrier Fq`] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(s:K->V->V) a (group_id M)` THEN
    ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier M ==> (g:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `S:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `P0 = RESTRICTION (group_carrier M)
           (\x. ring_mul w ((u:A->W) c)
                  (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                     (\a. ring_mul w (u(ring_pow r
                                        ((chi:K->A)(ring_inv Fq a)) n))
                                     ((g:V->W)((s:K->V->V) a x)))))` THEN
  SUBGOAL_THEN `(P0:V->W) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "P0" THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
      `S:(V->W)->bool`; `Fq:K ring`; `s:K->V->V`;
      `\a:K. (chi:K->A)(ring_inv Fq a)`; `c:A`; `n:num`; `g:V->W`]
     FVECT_HOPF_ORDER_PROJECTOR)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
                    ==> (m:(W->W)->V->V) g (group_id M) = group_id M`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:W->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:W->W` o check (fun th ->
      can (find_term ((=) `group_homomorphism:(V group#V group)->(V->V)->bool`))
          (concl th))) THEN
    ASM_SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `P0:V->W`]
    HOPF_ORDER_COUNIT) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
          ==> ring_mul w ((u:A->W) c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                                  ((g:V->W)((s:K->V->V) a (s b x))))) =
              ring_mul w (u(ring_pow r (chi b) n))
                (ring_mul w (u c)
                  (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                    (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq a)) n))
                                    (g(s a x)))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`; `Fq:K ring`;
      `s:K->V->V`; `\a:K. (chi:K->A)(ring_inv Fq a)`; `c:A`; `n:num`;
      `g:V->W`; `b:K`; `x:V`]
     FVECT_PROJECTOR_EIGEN)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_INV_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `P0:V->W`;
                   `RESTRICTION (group_carrier M) (\x:V. (u:A->W) d)`;
                   `d:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [hopf_order] o check (fun th -> concl th =
        `hopf_order (r,w) (u:A->W) (M:V group) m (S:(V->W)->bool)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(P0:V->W) (group_id M) = (u:A->W) d`)) THEN
    EXPAND_TAC "P0" THEN ASM_REWRITE_TAC[RESTRICTION; GROUP_ID];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:K->V->V) b (group_id M) = group_id M` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:K`; `x:V`] (ASSUME
   `!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
          ==> ring_mul w ((u:A->W) c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                                  ((g:V->W)((s:K->V->V) a (s b x))))) =
              ring_mul w (u(ring_pow r (chi b) n))
                (ring_mul w (u c)
                  (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                    (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq a)) n))
                                    (g(s a x)))))`)) THEN
  REWRITE_TAC[ASSUME `(b:K) IN ring_carrier Fq`; ASSUME `~(b:K = ring_0 Fq)`;
              ASSUME `(x:V) IN group_carrier M`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`b:K`; `group_id M:V`] (ASSUME
   `!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
          ==> ring_mul w ((u:A->W) c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                                  ((g:V->W)((s:K->V->V) a (s b x))))) =
              ring_mul w (u(ring_pow r (chi b) n))
                (ring_mul w (u c)
                  (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                    (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq a)) n))
                                    (g(s a x)))))`)) THEN
  REWRITE_TAC[ASSUME `(b:K) IN ring_carrier Fq`; ASSUME `~(b:K = ring_0 Fq)`;
              GROUP_ID] THEN
  REWRITE_TAC[ASSUME `(s:K->V->V) b (group_id M) = group_id M`] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_LDISTRIB THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_SUM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_SUM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let FVECT_HOPF_ORDER_PIECE_PRODUCT = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s e0 chi c j k l Yj Yk Yl.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        e0 IN group_carrier M /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_0 Fq) = ring_0 r /\
        c IN ring_carrier r /\ ~(j = 0) /\
        Yj IN S /\ Yj(group_id M) = ring_0 w /\
        (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
               ==> Yj(s b x) = ring_mul w (u(ring_pow r (chi b) j)) (Yj x)) /\
        (!f. f IN S /\ f(group_id M) = ring_0 w /\
             (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                    x IN group_carrier M
                    ==> f(s b x) = ring_mul w (u(ring_pow r (chi b) k)) (f x))
             ==> ?d. d IN ring_carrier r /\
                     !x. x IN group_carrier M ==> f x = ring_mul w
                       (u d) (Yk x)) /\
        (!f. f IN S /\ f(group_id M) = ring_0 w /\
             (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                    x IN group_carrier M
                    ==> f(s b x) = ring_mul w (u(ring_pow r (chi b) l)) (f x))
             ==> ?d. d IN ring_carrier r /\
                     !x. x IN group_carrier M ==> f x = ring_mul w
                       (u d) (Yl x)) /\
        (!x. x IN group_carrier M ==> Yk x IN ring_carrier w) /\
        (!x. x IN group_carrier M ==> Yl x IN ring_carrier w)
        ==> ?d. d IN ring_carrier r /\
                ring_mul w (Yj e0)
                  (u(ring_sum r (ring_carrier Fq)
                      (\a. ring_sum r (ring_carrier Fq)
                         (\b. ring_mul r
                               (ring_mul r
                                 (if a = ring_0 Fq
                                  then ring_neg r (ring_mul r c
                                    (ring_sum r (ring_carrier Fq
                                                 DELETE ring_0 Fq)
                                      (\a'. ring_pow r
                                       (chi(ring_inv Fq a')) k)))
                                  else ring_mul r c
                                    (ring_pow r (chi(ring_inv Fq a)) k))
                                 (if b = ring_0 Fq
                                  then ring_neg r (ring_mul r c
                                    (ring_sum r (ring_carrier Fq
                                                 DELETE ring_0 Fq)
                                      (\b'. ring_pow r
                                       (chi(ring_inv Fq b')) l)))
                                  else ring_mul r c
                                    (ring_pow r (chi(ring_inv Fq b)) l)))
                               (ring_pow r (chi(ring_add Fq a b)) j))))) =
                ring_mul w (u d) (ring_mul w (Yk e0) (Yl e0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism] o
    check (fun th -> concl th = `ring_monomorphism(r,w) (u:A->W)`)) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier Fq
                    ==> (s:K->V->V) a (group_id M) = group_id M`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:K`; `group_id M:V`; `group_id M:V`] (ASSUME
     `!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
              y IN group_carrier M
              ==> (s:K->V->V) a (group_mul M x y) = group_mul M (s a x)
                (s a y)`)) THEN
    REWRITE_TAC[GROUP_ID; ASSUME `(a:K) IN ring_carrier Fq`] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(s:K->V->V) a (group_id M)` THEN
    ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:K->V->V) (ring_0 Fq) e0 = group_id M` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_0 Fq:K`; `ring_0 Fq:K`; `e0:V`] (ASSUME
     `!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
              x IN group_carrier M
              ==> (s:K->V->V) (ring_add Fq a b) x = group_mul M (s a x)
                (s b x)`)) THEN
    REWRITE_TAC[RING_0; ASSUME `(e0:V) IN group_carrier M`] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(s:K->V->V) (ring_0 Fq) e0` THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g x. g IN S /\ x IN group_carrier M
                      ==> (g:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `S:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->W) c IN ring_carrier w` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (g:V->W). (!x. x IN group_carrier M ==> g x IN ring_carrier w)
        ==> ring_sum w (ring_carrier Fq)
              (\a. ring_mul w ((u:A->W)(if a = ring_0 Fq
                        then ring_neg r (ring_mul r c
                          (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                            (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a')) n)))
                        else ring_mul r c (ring_pow r (chi(ring_inv Fq a)) n)))
                   (g((s:K->V->V) a e0))) =
            ring_sub w
              (ring_mul w (u c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq a)) n))
                                  (g(s a e0)))))
              (ring_mul w (u c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r (chi(ring_inv Fq a)) n))
                                  (g(s a (group_id M))))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!a. a IN ring_carrier Fq
           ==> (u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq a)) n)
               IN ring_carrier w) /\
      (u:A->W)(ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                 (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a')) n)) =
      ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                 (\a'. u(ring_pow r (chi(ring_inv Fq a')) n))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_POW; RING_INV];
        MP_TAC(ISPECL [`\a':K. ring_pow r ((chi:K->A)(ring_inv Fq a')) n`;
                       `ring_carrier (Fq:K ring) DELETE ring_0 Fq`]
          (MATCH_MP RING_HOMOMORPHISM_SUM
            (ASSUME `ring_homomorphism (r,w) (u:A->W)`))) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_INV];
          REWRITE_TAC[o_DEF]]];
      ALL_TAC] THEN
    W(fun (asl,w') -> let gg = rand(lhs w') in
    MP_TAC(ISPECL [`w:W ring`; gg; `ring_carrier(Fq:K ring)`; `ring_0 Fq:K`]
      RING_SUM_DELETE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC RING_MUL THEN
      ASM_REWRITE_TAC[RING_SUM];
      ASM_SIMP_TAC[GROUP_ID]];
    ALL_TAC] THEN
    DISCH_TAC THEN
  W(fun (asl,w') ->
    let gg = rand(lhs w') in
    let sx = mk_comb(`ring_sum (w:W ring)
                      (ring_carrier (Fq:K ring) DELETE ring_0 Fq)`,
                     gg) in
    SUBGOAL_THEN (mk_eq(sx, lhand(rand w'))) ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w (ring_carrier (Fq:K ring) DELETE ring_0 Fq)
          (\a. ring_mul w ((u:A->W) c)
                 (ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                             ((g:V->W)((s:K->V->V) a e0))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN
        REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(chi:K->A)(ring_inv Fq a) IN ring_carrier r`
        ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                            RING_POW]) THEN
        MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
        ASM_SIMP_TAC[RING_POW] THEN
        ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MATCH_MP_TAC RING_SUM_LMUL THEN
        ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
      ALL_TAC]) THEN
    W(fun (asl,w') ->
    let gg = rand(lhs w') in
    let g0 = rhs(concl(BETA_CONV(mk_comb(gg,`ring_0 Fq:K`)))) in
    let bb = rand(rand w') in
    SUBGOAL_THEN (mk_eq(g0, mk_comb(`ring_neg (w:W ring)`, bb)))
      ASSUME_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
          (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a')) n) IN ring_carrier r`
      ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
        MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
      SUBGOAL_THEN
       `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
          (\a. ring_mul w ((u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                          ((g:V->W)((s:K->V->V) a (group_id M)))) =
        ring_mul w (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                      (\a'. u(ring_pow r (chi(ring_inv Fq a')) n)))
                   (g(group_id M))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
            (\a. ring_mul w ((u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq a)) n))
                            ((g:V->W)(group_id M)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_DELETE] THEN
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC RING_SUM_RMUL THEN
          ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; GROUP_ID]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`w:W ring`; `(u:A->W) c`;
        `ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
           (\a'. (u:A->W)(ring_pow r ((chi:K->A)(ring_inv Fq a')) n))`;
        `(g:V->W)(group_id M)`]
       (RING_RULE `!w (a:W) b c. a IN ring_carrier w /\ b IN ring_carrier w /\
                     c IN ring_carrier w
                     ==> ring_mul w (ring_neg w (ring_mul w a b)) c =
                         ring_neg w (ring_mul w a (ring_mul w b c))`)) THEN
      ASM_SIMP_TAC[RING_SUM; GROUP_ID];
      ALL_TAC]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term (aconv
      `ring_sub (w:W ring)`)) (rand(concl th)) &&
    can (find_term (aconv `ring_carrier (Fq:K ring) DELETE ring_0 Fq`))
        (lhs(concl th)))) THEN
  W(fun (asl,w') ->
    let eq = lhand w' in
    let x = lhs eq and y = lhand(rand eq) and z = rand(rand eq) in
    MP_TAC(ISPECL [`w:W ring`; x; y; z] RING_EQ_SUB_LADD)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_SUM; RING_POW; RING_INV; RING_0];
      ASM_SIMP_TAC[RING_0]];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[ring_sub];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (Y:V->W).
      (!f. f IN S /\ f(group_id M) = ring_0 w /\
           (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                  x IN group_carrier M
                  ==> f((s:K->V->V) b x) =
                      ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) b) n)) (f x))
           ==> ?d. d IN ring_carrier r /\
                   !x. x IN group_carrier M ==> f x = ring_mul w (u d) (Y x))
      ==> !g. g IN S
              ==> ?d. d IN ring_carrier r /\
                      ring_sum w (ring_carrier Fq)
                        (\a. ring_mul w (u(if a = ring_0 Fq
                               then ring_neg r (ring_mul r c
                                 (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                                   (\a'. ring_pow r (chi(ring_inv Fq a')) n)))
                               else ring_mul r c
                                 (ring_pow r (chi(ring_inv Fq a)) n)))
                          (g(s a e0))) =
                      ring_mul w (u d) (Y e0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `chi:K->A`; `c:A`; `n:num`; `g:V->W`]
      FVECT_HOPF_ORDER_PIECE_PROJECTION) THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w') ->
      let qf = lhand(lhand(lhand w')) in
      ABBREV_TAC (mk_eq(`qf:V->W`, qf))) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `qf:V->W` o check (fun th ->
      can (find_term (fun t -> is_var t && fst(dest_var t) = "Y")) (concl th) &&
      is_forall(concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "qf" THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_ID] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN MATCH_MP_TAC RING_MUL THEN
      ASM_REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e0:V`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "qf" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `ring_sub (w:W ring)`)) (concl th) &&
      can (find_term (aconv `ring_carrier(Fq:K ring)`)) (concl th) &&
      not(can (find_term (fun t -> is_var t && fst(dest_var t) = "qf"))
                         (concl th)))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
    `S:(V->W)->bool`; `ring_carrier(Fq:K ring)`;
    `\a. (u:A->W)(if a = ring_0 Fq
           then ring_neg r (ring_mul r c
             (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
               (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a')) k)))
           else ring_mul r c (ring_pow r (chi(ring_inv Fq a)) k))`;
    `\a. (s:K->V->V) a e0`;
    `ring_carrier(Fq:K ring)`;
    `\b. (u:A->W)(if b = ring_0 Fq
           then ring_neg r (ring_mul r c
             (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
               (\b'. ring_pow r ((chi:K->A)(ring_inv Fq b')) l)))
           else ring_mul r c (ring_pow r (chi(ring_inv Fq b)) l))`;
    `\b. (s:K->V->V) b e0`;
    `(Yk:V->W) e0`; `(Yl:V->W) e0`; `Yj:V->W`]
   HOPF_ORDER_COMULTIPLICATION_PAIRING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_THEN
     `!x y. x IN ring_carrier r /\ y IN ring_carrier r /\ (u:A->W) x = u y
            ==> x = y` (K ALL_TAC) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_SUM; RING_POW; RING_INV] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier Fq
        ==> (Yj:V->W)((s:K->V->V) t e0) =
            ring_mul w ((u:A->W)(ring_pow r ((chi:K->A) t) j)) (Yj e0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K` THEN DISCH_TAC THEN ASM_CASES_TAC `t = ring_0 Fq:K` THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW_ZERO] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LZERO THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(al:K->A) (be:K->A).
      (!a. a IN ring_carrier Fq ==> al a IN ring_carrier r /\ be a IN
       ring_carrier r)
      ==> ring_mul w ((Yj:V->W) e0)
            ((u:A->W)(ring_sum r (ring_carrier Fq)
              (\a. ring_sum r (ring_carrier Fq)
                 (\b. ring_mul r (ring_mul r (al a) (be b))
                        (ring_pow r ((chi:K->A)(ring_add Fq a b)) j))))) =
          ring_sum w (ring_carrier Fq)
            (\a. ring_sum w (ring_carrier Fq)
               (\b. ring_mul w (ring_mul w (u(al a)) (u(be b)))
                      (Yj(group_mul M ((s:K->V->V) a e0) (s b e0)))))`
  (fun th -> MATCH_MP_TAC th) THENL
   [REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Yj:V->W) e0 IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
          ==> (u:A->W)(ring_mul r (ring_mul r (al a) (be b))
                         (ring_pow r ((chi:K->A)(ring_add Fq a b)) j)) =
              ring_mul w (ring_mul w (u(al a)) (u(be b)))
                         (u(ring_pow r (chi(ring_add Fq a b)) j)) /\
              (u(al a)) IN ring_carrier w /\ (u(be b)) IN ring_carrier w /\
              (u(ring_pow r (chi(ring_add Fq a b)) j)) IN ring_carrier w /\
              (Yj:V->W)(group_mul M ((s:K->V->V) a e0) (s b e0)) =
              ring_mul w (u(ring_pow r (chi(ring_add Fq a b)) j)) (Yj e0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(al:K->A) a IN ring_carrier r /\ (be:K->A) b IN
                  ring_carrier r /\
                  ring_pow r ((chi:K->A)(ring_add Fq a b)) j IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_ADD]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                          RING_MUL]);
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`a:K`; `b:K`; `e0:V`] (ASSUME
       `!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                x IN group_carrier M
                ==> (s:K->V->V) (ring_add Fq a b) x = group_mul M (s a x)
                  (s b x)`)) THEN
      REWRITE_TAC[ASSUME `(a:K) IN ring_carrier Fq`;
                  ASSUME `(b:K) IN ring_carrier Fq`;
                  ASSUME `(e0:V) IN group_carrier M`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (aconv `(Yj:V->W) e0`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_ADD]];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
          ==> ring_mul r (ring_mul r ((al:K->A) a) ((be:K->A) b))
                (ring_pow r ((chi:K->A)(ring_add Fq a b)) j) IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC RING_POW) THEN ASM_SIMP_TAC[RING_ADD];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (ring_carrier Fq)
      (\a. ring_sum w (ring_carrier Fq)
         (\b. ring_mul w ((Yj:V->W) e0)
               ((u:A->W)(ring_mul r (ring_mul r ((al:K->A) a) ((be:K->A) b))
                   (ring_pow r ((chi:K->A)(ring_add Fq a b)) j)))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\a. ring_sum r (ring_carrier Fq)
             (\b. ring_mul r (ring_mul r ((al:K->A) a) ((be:K->A) b))
                    (ring_pow r ((chi:K->A)(ring_add Fq a b)) j))`;
      `ring_carrier(Fq:K ring)`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism (r,w) (u:A->W)`))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[RING_SUM];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[RING_SUM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\b. ring_mul r (ring_mul r ((al:K->A) a) ((be:K->A) b))
             (ring_pow r ((chi:K->A)(ring_add Fq a b)) j)`;
      `ring_carrier(Fq:K ring)`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism (r,w) (u:A->W)`))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:K`; `b:K`] (ASSUME
     `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
          ==> (u:A->W)(ring_mul r (ring_mul r (al a) (be b))
                         (ring_pow r ((chi:K->A)(ring_add Fq a b)) j)) =
              ring_mul w (ring_mul w (u(al a)) (u(be b)))
                         (u(ring_pow r (chi(ring_add Fq a b)) j)) /\
              (u(al a)) IN ring_carrier w /\ (u(be b)) IN ring_carrier w /\
              (u(ring_pow r (chi(ring_add Fq a b)) j)) IN ring_carrier w /\
              (Yj:V->W)(group_mul M ((s:K->V->V) a e0) (s b e0)) =
              ring_mul w (u(ring_pow r (chi(ring_add Fq a b)) j))
                (Yj e0)`)) THEN
    REWRITE_TAC[ASSUME `(a:K) IN ring_carrier Fq`;
                ASSUME `(b:K) IN ring_carrier Fq`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`w:W ring`; `(Yj:V->W) e0`;
                   `ring_mul w ((u:A->W)((al:K->A) a)) (u((be:K->A) b))`;
                   `(u:A->W)(ring_pow r ((chi:K->A)(ring_add Fq a b)) j)`]
     (RING_RULE `!w (y:W) p q. y IN ring_carrier w /\ p IN ring_carrier w /\
                               q IN ring_carrier w
                               ==> ring_mul w y (ring_mul w p q) =
                                   ring_mul w p (ring_mul w q y)`)) THEN
    ASM_SIMP_TAC[RING_MUL]];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN CONJ_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_SUM; RING_POW; RING_INV] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_INV]]);;

let FVECT_HOPF_ORDER_PIECE_MUL = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s chi k l Yk Yl Y.
        ring_homomorphism (r,w) u /\ hopf_order (r,w) u M m S /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        Yk IN S /\ Yk(group_id M) = ring_0 w /\
        (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
               ==> Yk(s b x) = ring_mul w (u(ring_pow r (chi b) k)) (Yk x)) /\
        Yl IN S /\ Yl(group_id M) = ring_0 w /\
        (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\ x IN group_carrier M
               ==> Yl(s b x) = ring_mul w (u(ring_pow r (chi b) l)) (Yl x)) /\
        (!f. f IN S /\ f(group_id M) = ring_0 w /\
             (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                    x IN group_carrier M
                    ==> f(s b x) = ring_mul w
                      (u(ring_pow r (chi b) (k + l))) (f x))
             ==> ?d. d IN ring_carrier r /\
                     !x. x IN group_carrier M ==> f x = ring_mul w (u d) (Y x))
        ==> ?d. d IN ring_carrier r /\
                !x. x IN group_carrier M
                    ==> ring_mul w (Yk x) (Yl x) = ring_mul w (u d) (Y x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier M
                    ==> (Yk:V->W) x IN ring_carrier w /\ (Yl:V->W) x IN
                      ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `S:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (group_carrier M)
    (\x. ring_mul w ((Yk:V->W) x) ((Yl:V->W) x))` o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_var t && fst(dest_var t) = "Y"))
       (concl th))) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `Yk:V->W`; `Yl:V->W`;
                   `ring_0 r:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
    ASM_SIMP_TAC[RING_0] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[RING_0];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
      SUBGOAL_THEN `(chi:K->A) b IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                          RING_POW]) THEN
      SUBGOAL_THEN `(u:A->W)(ring_pow r ((chi:K->A) b) k) IN ring_carrier w /\
                    (u:A->W)(ring_pow r ((chi:K->A) b) l) IN ring_carrier w`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_POW];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`w:W ring`; `(u:A->W)(ring_pow r ((chi:K->A) b) k)`;
                     `(Yk:V->W) x`; `(u:A->W)(ring_pow r ((chi:K->A) b) l)`;
                     `(Yl:V->W) x`]
       (RING_RULE `!w (a:W) b c d. a IN ring_carrier w /\ b IN ring_carrier w /\
                     c IN ring_carrier w /\ d IN ring_carrier w
                     ==> ring_mul w (ring_mul w a b) (ring_mul w c d) =
                         ring_mul w (ring_mul w a c) (ring_mul w b d)`)) THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:V` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let FVECT_EXPONENT_CONGRUENCE = prove
 (`!q0 k t. (q0 + 1) divides (q0 * k + t) ==> (t == k) (mod (q0 + 1))`,
  NUMBER_TAC);;

let FVECT_EXPONENT_CONDITION = prove
 (`!q1 k l t.
        k < q1 /\ l < q1 /\ t <= k + l
        ==> (q1 divides ((q1 - 1) * k + t) /\
             q1 divides ((q1 - 1) * l + ((k + l) - t)) <=> t = k)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `?q0. q1 = q0 + 1` (X_CHOOSE_THEN `q0:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `q1 - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
    MP_TAC(SPECL [`q0:num`; `k:num`; `t:num`] FVECT_EXPONENT_CONGRUENCE) THEN
    ASM_REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT] THEN
    ASM_CASES_TAC `t < q0 + 1` THEN ASM_SIMP_TAC[MOD_LT] THEN
    MP_TAC(SPECL [`1`; `q0 + 1`; `t - (q0 + 1)`] (CONJUNCT1 MOD_MULT_ADD)) THEN
    SUBGOAL_THEN `1 * (q0 + 1) + (t - (q0 + 1)) = t` SUBST1_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `t - (q0 + 1) < q0 + 1`
      (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th])
    THENL [ASM_ARITH_TAC; ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THEN
    REWRITE_TAC[divides] THENL
     [EXISTS_TAC `k:num`; EXISTS_TAC `l:num`] THEN
    REWRITE_TAC[ADD_SUB2; ADD_SUB] THEN
    (SUBGOAL_THEN `?q0. q1 = q0 + 1`
     (X_CHOOSE_THEN `q0:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `q1 - 1` THEN ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[ADD_SUB] THEN ARITH_TAC]);;

let RING_SUM_DELETE_ZERO = prove
 (`!r (f:K->A) s a.
        FINITE s /\ a IN s /\ f a = ring_0 r
        ==> ring_sum r s f = ring_sum r (s DELETE a) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:K->A`; `s:K->bool`; `a:K`] RING_SUM_DELETE) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_SUB_RZERO; RING_SUM]);;

let FVECT_JACOBI_CONGRUENCE = prove
 (`!(Fq:K ring) (r:A ring) chi c t0 k l.
        integral_domain r /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        t0 IN ring_carrier r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r t0
                     (ring_sub r (ring_pow r (chi(ring_add Fq a b)) (k + l))
                        (ring_pow r (ring_add r (chi a) (chi b)) (k + l)))) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        1 <= k /\ 1 <= l /\
        k < CARD(ring_carrier Fq) - 1 /\ l < CARD(ring_carrier Fq) - 1
        ==> ring_divides r t0
              (ring_sub r
                (ring_sum r (ring_carrier Fq)
                  (\a. ring_sum r (ring_carrier Fq)
                     (\b. ring_mul r
                           (ring_mul r
                             (if a = ring_0 Fq
                              then ring_neg r (ring_mul r c
                                (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                                  (\a'. ring_pow r (chi(ring_inv Fq a')) k)))
                              else ring_mul r c
                                (ring_pow r (chi(ring_inv Fq a)) k))
                             (if b = ring_0 Fq
                              then ring_neg r (ring_mul r c
                                (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                                  (\b'. ring_pow r (chi(ring_inv Fq b')) l)))
                              else ring_mul r c
                                (ring_pow r (chi(ring_inv Fq b)) l)))
                           (ring_pow r (chi(ring_add Fq a b)) (k + l)))))
                (ring_of_num r (binom(k + l,k))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q1 = CARD(ring_carrier(Fq:K ring)) - 1` THEN
  SUBGOAL_THEN
   `!n. 1 <= n /\ n < (q1:num)
        ==> ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
              (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a')) n) = ring_0 r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
        (\a. ring_pow r ((chi:K->A) a) ((CARD(ring_carrier Fq) - 2) * n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_DELETE] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC FVECT_CHARACTER_INV_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`;
                   `(CARD(ring_carrier(Fq:K ring)) - 2) * n`]
      FVECT_CHARACTER_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(q1:num) divides
                 ((CARD(ring_carrier(Fq:K ring)) - 2) * n)` THEN
    SUBGOAL_THEN `CARD(ring_carrier(Fq:K ring)) - 2 = q1 - 1` SUBST1_TAC THENL
     [EXPAND_TAC "q1" THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `?q0. q1 = q0 + 1` (X_CHOOSE_THEN `q0:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `q1 - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_SUB] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (NUMBER_RULE `!q0 n. (q0 + 1) divides (q0 * n) ==> (q0 + 1)
                    divides n`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
          ==> (chi:K->A) a IN ring_carrier r /\ chi(ring_inv Fq a) IN
            ring_carrier r /\
              chi(ring_add Fq a b) IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_INV; RING_ADD]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG_0] THEN
  W(fun (asl,w') ->
    let tt = lhand(rand w') in
    let ff = rand tt in
    MP_TAC(ISPECL [`r:A ring`; ff; `ring_carrier(Fq:K ring)`; `ring_0 Fq:K`]
      RING_SUM_DELETE_ZERO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN BETA_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul r c (ring_pow r ((chi:K->A)(ring_inv Fq b)) l)
                  IN ring_carrier r /\
                  ring_pow r ((chi:K->A)(ring_add Fq (ring_0 Fq) b)) (k + l)
                  IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_INV];
        MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_ADD; RING_0]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0; RING_POW; RING_ADD];
    DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w') ->
    let tt = lhand(rand w') in
    SUBGOAL_THEN (mk_eq(tt,
     `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
       (\a. ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
          (\b. ring_mul r
                (ring_mul r (ring_mul r c
                             (ring_pow r ((chi:K->A)(ring_inv Fq a)) k))
                            (ring_mul r c (ring_pow r (chi(ring_inv Fq b)) l)))
                (ring_pow r (chi(ring_add Fq a b)) (k + l))))`))
                  SUBST1_TAC) THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (asl,w') ->
      let ff = rand(lhs w') in
      MP_TAC(ISPECL [`r:A ring`; ff; `ring_carrier(Fq:K ring)`; `ring_0 Fq:K`]
        RING_SUM_DELETE_ZERO)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN BETA_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul r c (ring_pow r ((chi:K->A)(ring_inv Fq a)) k)
                    IN ring_carrier r /\
                    ring_pow r ((chi:K->A)(ring_add Fq a (ring_0 Fq))) (k + l)
                    IN ring_carrier r`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_INV];
          MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_ADD; RING_0]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num r (binom(k + l,k)) =
    ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
       (\a. ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
          (\b. ring_mul r
                (ring_mul r (ring_mul r c
                             (ring_pow r ((chi:K->A)(ring_inv Fq a)) k))
                            (ring_mul r c (ring_pow r (chi(ring_inv Fq b)) l)))
                (ring_pow r (ring_add r (chi a) (chi b)) (k + l))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `k:num`; `l:num`;
                   `k + l:num`; `k:num`] FVECT_JACOBI_BINOMIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LE_ADD] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `CARD(ring_carrier(Fq:K ring)) - 2 = q1 - 1` SUBST1_TAC THENL
       [EXPAND_TAC "q1" THEN ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FVECT_EXPONENT_CONDITION THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul r (ring_mul r c c)
       (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
         (\a. ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
            (\b. ring_mul r
                  (ring_mul r (ring_pow r ((chi:K->A)(ring_inv Fq a)) k)
                              (ring_pow r (chi(ring_inv Fq b)) l))
                  (ring_pow r (ring_add r (chi a) (chi b)) (k + l)))))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `c:A`; `ring_of_num r (binom(k + l,k)):A`;
                     `ring_of_num r q1:A`]
       (RING_RULE `!r (c:A) b q. c IN ring_carrier r /\ b IN ring_carrier r /\
                     q IN ring_carrier r
                     ==> ring_mul r (ring_mul r c c)
                       (ring_mul r b (ring_mul r q q)) =
                         ring_mul r b (ring_mul r (ring_mul r c q)
                                       (ring_mul r c q))`)) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[RING_MUL_RID; RING_1; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. a IN ring_carrier Fq DELETE ring_0 Fq /\
            b IN ring_carrier Fq DELETE ring_0 Fq
            ==> ring_mul r (ring_pow r ((chi:K->A)(ring_inv Fq a)) k)
                           (ring_pow r (chi(ring_inv Fq b)) l) IN
                             ring_carrier r /\
                ring_pow r (ring_add r (chi a) (chi b)) (k + l) IN
                  ring_carrier r`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN
        ASM_SIMP_TAC[RING_INV];
        MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; FINITE_DELETE; RING_SUM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; FINITE_DELETE];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow r ((chi:K->A)(ring_inv Fq a)) k IN ring_carrier r /\
      ring_pow r ((chi:K->A)(ring_inv Fq b)) l IN ring_carrier r /\
      ring_pow r (ring_add r ((chi:K->A) a) (chi b)) (k + l) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN
      TRY(MATCH_MP_TAC RING_ADD) THEN ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`;
                   `ring_pow r ((chi:K->A)(ring_inv Fq a)) k`;
                   `ring_pow r ((chi:K->A)(ring_inv Fq b)) l`;
                   `ring_pow r (ring_add r ((chi:K->A) a) (chi b)) (k + l)`]
     (RING_RULE `!r (c:A) x y z. c IN ring_carrier r /\ x IN ring_carrier r /\
                   y IN ring_carrier r /\ z IN ring_carrier r
                   ==> ring_mul r (ring_mul r c c)
                     (ring_mul r (ring_mul r x y) z) =
                       ring_mul r (ring_mul r (ring_mul r c x)
                                   (ring_mul r c y)) z`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
          ==> ring_mul r (ring_mul r c
                          (ring_pow r ((chi:K->A)(ring_inv Fq a)) k))
                         (ring_mul r c (ring_pow r (chi(ring_inv Fq b)) l))
              IN ring_carrier r /\
              ring_pow r (chi(ring_add Fq a b)) (k + l) IN ring_carrier r /\
              ring_pow r (ring_add r (chi a) (chi b)) (k + l) IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_INV];
      MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[RING_ADD];
      MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; RING_SUM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_DIVIDES_RING_SUM THEN
  UNDISCH_THEN
   `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
          ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ (chi:K->A) a = chi b
          ==> a = b` (K ALL_TAC) THEN
  ASM_SIMP_TAC[FINITE_DELETE; RING_OF_NUM; IN_DELETE] THEN
  X_GEN_TAC `a:K` THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_DIVIDES_RING_SUM THEN
  ASM_SIMP_TAC[FINITE_DELETE; RING_OF_NUM; IN_DELETE] THEN
  X_GEN_TAC `b:K` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB] THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `t0:A`)) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

let FVECT_JACOBI_TEICHMULLER_GENERATION = prove
 (`!(Fq:K ring) (r:A ring) chi c k l.
        integral_domain r /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        1 <= k /\ 1 <= l /\ k + l <= CARD(ring_carrier Fq) - 1
        ==> ring_divides r (ring_of_num r (ring_char Fq))
              (ring_sub r
                (ring_sum r (ring_carrier Fq)
                  (\a. ring_sum r (ring_carrier Fq)
                     (\b. ring_mul r
                           (ring_mul r
                             (if a = ring_0 Fq
                              then ring_neg r (ring_mul r c
                                (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                                  (\a'. ring_pow r (chi(ring_inv Fq a')) k)))
                              else ring_mul r c
                                (ring_pow r (chi(ring_inv Fq a)) k))
                             (if b = ring_0 Fq
                              then ring_neg r (ring_mul r c
                                (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                                  (\b'. ring_pow r (chi(ring_inv Fq b')) l)))
                              else ring_mul r c
                                (ring_pow r (chi(ring_inv Fq b)) l)))
                           (ring_pow r (chi(ring_add Fq a b)) (k + l)))))
                (ring_of_num r (binom(k + l,k))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FVECT_JACOBI_CONGRUENCE THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DIVIDES_POW_SUB THEN
    ASM_SIMP_TAC[RING_ADD];
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let RING_DIVIDES_OF_NUM_PRIME = prove
 (`!(r:A ring) p n.
        prime p /\ ~(ring_unit r (ring_of_num r p)) /\
        ring_divides r (ring_of_num r p) (ring_of_num r n)
        ==> p divides n`,
  REPEAT STRIP_TAC THEN REFUTE_THEN ASSUME_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(p divides (n:num))` THEN
    ASM_REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `p:num`] BEZOUT_ADD_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `x:num`
    (X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime] o check (fun th ->
      concl th = `prime p`)) THEN
    DISCH_THEN(MP_TAC o SPEC `d:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(p divides (n:num))` THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~(ring_unit r (ring_of_num r p:A))` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM RING_DIVIDES_ONE] THEN
  SUBGOAL_THEN
   `ring_1 r:A =
    ring_sub r (ring_mul r (ring_of_num r n) (ring_of_num r x))
               (ring_mul r (ring_of_num r p) (ring_of_num r y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    MATCH_MP_TAC(RING_RULE
                 `!r (a:A) b. a IN ring_carrier r /\ b IN ring_carrier r
                             ==> b = ring_sub r (ring_add r a b) a`) THEN
    REWRITE_TAC[RING_OF_NUM; RING_1];
    MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[RING_OF_NUM];
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN
      REWRITE_TAC[RING_OF_NUM; RING_DIVIDES_REFL]]]);;

let FVECT_PROFILE_UNITS = prove
 (`!r (t:A) p n (c:num->A) d d'.
        DVR r /\ ring_irreducible r t /\ 3 <= p /\ ~(n = 0) /\
        (!i. i < n ==> c i IN ring_carrier r /\ ~(c i = ring_0 r) /\
                       d i IN ring_carrier r /\ d' i IN ring_carrier r /\
                       ring_divides r (d i) t) /\
        (!i. i < n ==> ring_mul r (ring_pow r (c i) p) (d' i) =
                       ring_mul r (d i) (c ((i + 1) MOD n)))
        ==> !i. i < n ==> ring_unit r (c i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible] o
    check (fun th -> concl th = `ring_irreducible r (t:A)`)) THEN
  REFUTE_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:num->A`; `n:num`]
    DVR_FINITE_DIVISIBLE_MAX) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_unit r ((c:num->A) i0))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_unit r ((c:num->A) j))` THEN
    REWRITE_TAC[RING_UNIT_DIVIDES] THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `(c:num->A) i0` THEN ASM_SIMP_TAC[GSYM RING_UNIT_DIVIDES];
    ALL_TAC] THEN
  ABBREV_TAC `i1 = (i0 + 1) MOD n` THEN
  SUBGOAL_THEN `(i1:num) < n` ASSUME_TAC THENL
   [EXPAND_TAC "i1" THEN REWRITE_TAC[MOD_LT_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r ((c:num->A) i1) (c i0)` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[ring_divides]] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `ring_divides r t ((c:num->A) i0)` MP_TAC THENL
   [MATCH_MP_TAC DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ring_divides]] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `ring_divides r ((d:num->A) i0) t` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[ring_divides]] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `?k. (p:num) = k + 3` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `p - 3` THEN UNDISCH_TAC `3 <= (p:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i0:num` o check
   (fun th -> can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th)))
  THEN REWRITE_TAC[ASSUME `(i0:num) < n`; ASSUME `(i0 + 1) MOD n = i1`] THEN
  SUBST1_TAC(ASSUME `(c:num->A) i0 = ring_mul r t g`) THEN
  SIMP_TAC[RING_POW_ADD; RING_MUL_POW; RING_MUL;
           ASSUME `(t:A) IN ring_carrier r`;
           ASSUME `(g:A) IN ring_carrier r`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit r (t:A)`
   (fun th -> UNDISCH_TAC `~ring_unit r (t:A)` THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `i1:num` th) THEN
                           MP_TAC(SPEC `i0:num` th)) o check
   (fun th -> is_forall(concl th) &&
              can (find_term ((=) `ring_0:A ring->A`)) (concl th))) THEN
  REWRITE_TAC[ASSUME `(i0:num) < n`; ASSUME `(i1:num) < n`] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul r (ring_pow r t k) (ring_mul r (ring_pow r g k)
    (ring_mul r (ring_pow r g 2) (ring_mul r ((d':num->A) i0)
    (ring_mul r e f))))` THEN
  CONJ_TAC THENL
   [REPEAT((MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE MATCH_MP_TAC RING_POW)
    THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(c:num->A) i1`; `(d:num->A) i0`;
                 `(d':num->A) i0`; `e:A`; `g:A`; `f:A`; `t:A`;
                 `ring_pow r (t:A) k`; `ring_pow r (g:A) k`]
   (INTEGRAL_DOMAIN_RULE
     `!r:A ring c1 d d' e g f t Tk Gk.
        integral_domain r /\ c1 IN ring_carrier r /\ d IN ring_carrier r /\
        d' IN ring_carrier r /\ e IN ring_carrier r /\ g IN ring_carrier r /\
        f IN ring_carrier r /\ t IN ring_carrier r /\
        Tk IN ring_carrier r /\ Gk IN ring_carrier r /\
        ~(ring_mul r t g = ring_0 r) /\ ~(t = ring_0 r) /\
        ring_mul r t g = ring_mul r c1 e /\ t = ring_mul r d f /\
        ring_mul r (ring_mul r (ring_mul r Tk (ring_pow r t 3))
                                (ring_mul r Gk (ring_pow r g 3))) d' =
        ring_mul r d c1
        ==> ring_mul r t (ring_mul r Tk (ring_mul r Gk
              (ring_mul r (ring_pow r g 2) (ring_mul r d' (ring_mul r e f))))) =
            ring_1 r`)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
         ACCEPT_TAC(TRANS (SYM(ASSUME `(c:num->A) i0 = ring_mul r t g`))
                          (ASSUME `(c:num->A) i0 = ring_mul r (c i1) e`));
         UNDISCH_TAC `~((c:num->A) i0 = ring_0 r)` THEN
         REWRITE_TAC[ASSUME `(c:num->A) i0 = ring_mul r t g`] THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Binomial coefficients at prime powers.                                    *)
(* ------------------------------------------------------------------------- *)

let PRIME_DIVIDES_BINOM_MULTIPLE = prove
 (`!p i m k. prime p /\ (p EXP i) divides m /\ 0 < k /\ k < p EXP i
             ==> p divides binom(m,k)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p divides binom(m,k)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `k:num`] DIVIDES_GCD_BINOM) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p EXP i) divides gcd(m,k)` MP_TAC THENL
   [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `binom(m,k)` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_MESON_TAC[DIVIDES_TRANS];
      REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ_NONDIVISIBLE]];
    DISCH_TAC THEN
    SUBGOAL_THEN `(p EXP i) divides k` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `gcd(m:num,k)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]]);;

let PRIME_NOT_DIVIDES_BINOM_PRED = prove
 (`!p i m j. prime p /\ (p EXP i) divides m /\ ~(m = 0) /\ j < p EXP i
             ==> ~(p divides binom(m - 1,j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[binom; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `i:num`; `m:num`; `SUC j`]
      PRIME_DIVIDES_BINOM_MULTIPLE) THEN
    ASM_REWRITE_TAC[LT_0] THEN
    SUBGOAL_THEN `binom(m,SUC j) = binom(m - 1,SUC j) + binom(m - 1,j)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `m = SUC(m - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th])
      THENL [ASM_ARITH_TAC; REWRITE_TAC[binom]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[NUMBER_RULE
     `!p a b:num. p divides a + b /\ p divides a ==> p divides b`]]);;

let PRIME_NOT_DIVIDES_BINOM_EXACT = prove
 (`!p i m. prime p /\ (p EXP i) divides m /\ ~((p EXP (i + 1)) divides m)
           ==> ~(p divides binom(m,p EXP i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((p EXP (i + 1)) divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP i = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`m - 1`; `p EXP i - 1`] BINOM_BOTH_STEP) THEN
  SUBGOAL_THEN `p EXP i - 1 + 1 = p EXP i /\ m - 1 + 1 = m`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides] o check (fun th -> concl th = `(p EXP i) divides m`))
  THEN
  REWRITE_TAC[GSYM MULT_ASSOC; EQ_MULT_LCANCEL] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP PRIME_DIVPROD o CONJ (ASSUME `prime p`)) THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p EXP (i + 1)) divides (p EXP i * n))` THEN
    REWRITE_TAC[EXP_ADD; EXP_1] THEN
    UNDISCH_TAC `p divides (n:num)` THEN CONV_TAC NUMBER_RULE;
    MATCH_MP_TAC PRIME_NOT_DIVIDES_BINOM_PRED THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ASM_ARITH_TAC]]);;

let BINOM_PRIME_POWER_CARRY = prove
 (`!p i. prime p
         ==> binom(p EXP (i + 1),p EXP i) =
             p * binom(p EXP (i + 1) - 1,p EXP i - 1) /\
             ~(p divides binom(p EXP (i + 1) - 1,p EXP i - 1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p EXP i = 0) /\ ~(p EXP (i + 1) = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`p EXP (i + 1) - 1`; `p EXP i - 1`] BINOM_BOTH_STEP) THEN
    SUBGOAL_THEN `p EXP i - 1 + 1 = p EXP i /\
                  p EXP (i + 1) - 1 + 1 = p EXP (i + 1)`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD; EXP_1; GSYM MULT_ASSOC; EQ_MULT_LCANCEL] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PRIME_NOT_DIVIDES_BINOM_PRED THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ARITH_TAC; ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Units of the DVR, generation, the power relations and uniqueness.         *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIT_CONGRUENT = prove
 (`!r p n (x:A).
        DVR r /\ prime p /\ ring_irreducible r (ring_of_num r p) /\
        ~(p divides n) /\ x IN ring_carrier r /\
        ring_divides r (ring_of_num r p) (ring_sub r x (ring_of_num r n))
        ==> ring_unit r x`,
  REPEAT STRIP_TAC THEN REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `n:num`] RING_DIVIDES_OF_NUM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num r n = ring_sub r x (ring_sub r x (ring_of_num r n:A))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `x:A`; `ring_of_num r n:A`]
     (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                           ==> y = ring_sub r x (ring_sub r x y)`)) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE THEN ASM_REWRITE_TAC[]]);;

let DVR_UNIT_OF_NUM = prove
 (`!r p n.
        DVR r /\ prime p /\ ring_irreducible r (ring_of_num r p) /\
        ~(p divides n)
        ==> ring_unit r (ring_of_num r n:A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DVR_UNIT_CONGRUENT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `n:num`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  SIMP_TAC[RING_SUB_REFL; RING_OF_NUM; RING_DIVIDES_0]);;

let DVR_PRIME_TIMES_UNIT = prove
 (`!r p n (x:A).
        DVR r /\ prime p /\ ring_irreducible r (ring_of_num r p) /\
        ~(p divides n) /\ x IN ring_carrier r /\
        ring_divides r (ring_pow r (ring_of_num r p) 2)
          (ring_sub r x (ring_of_num r (p * n)))
        ==> ?v. ring_unit r v /\ x = ring_mul r (ring_of_num r p) v`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [ring_divides] o check (fun th ->
      can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th))) THEN
  EXISTS_TAC
   `ring_add r (ring_of_num r n) (ring_mul r (ring_of_num r p) z):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DVR_UNIT_CONGRUENT THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `n:num`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_of_num r n:A`;
                   `ring_mul r (ring_of_num r p) z:A`]
     (RING_RULE `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                           ==> ring_sub r (ring_add r a b) a = b`)) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_REWRITE_TAC[RING_DIVIDES_REFL; RING_OF_NUM];
    UNDISCH_TAC
     `ring_sub r x (ring_of_num r (p * n)) =
      ring_mul r (ring_pow r (ring_of_num r p) 2) (z:A)` THEN
    REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A`; `ring_of_num r p:A`;
                   `ring_of_num r n:A`; `z:A`]
     (RING_RULE
       `!r x P N z:A.
          x IN ring_carrier r /\ P IN ring_carrier r /\
          N IN ring_carrier r /\ z IN ring_carrier r /\
          ring_sub r x (ring_mul r P N) = ring_mul r (ring_pow r P 2) z
          ==> x = ring_mul r P (ring_add r N (ring_mul r P z))`)) THEN
    ASM_REWRITE_TAC[RING_OF_NUM]]);;

let FVECT_CHARACTER_POW_CONG = prove
 (`!(Fq:K ring) (r:A ring) chi b m n.
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
        (m == n) (mod (CARD(ring_carrier Fq) - 1))
        ==> ring_pow r (chi b) m = ring_pow r (chi b) n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q1 = CARD(ring_carrier(Fq:K ring)) - 1` THEN
  SUBGOAL_THEN `ring_pow r ((chi:K->A) b) q1 = ring_1 r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Fq:K ring`; `b:K`] FINITE_FIELD_POW_CARD_SUB_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `b:K`; `q1:num`]
      FVECT_CHARACTER_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ring_pow r ((chi:K->A) b) k =
                    ring_pow r (chi b) (k MOD q1)`
   (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [X_GEN_TAC `k:num` THEN ASM_CASES_TAC `q1 = 0:num` THENL
     [ASM_REWRITE_TAC[MOD_ZERO]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP DIVISION) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
                          [CONJUNCT1 th]) THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE] THEN
    MATCH_MP_TAC RING_MUL_LID THEN ASM_SIMP_TAC[RING_POW];
    AP_TERM_TAC THEN ASM_REWRITE_TAC[GSYM CONG]]);;

let FVECT_HOPF_ORDER_GENERATOR_FAMILY = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s e0 chi c.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r
        ==> ?Y. (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1
             ==> Y n IN S /\ Y n (group_id M) = ring_0 w /\
                 (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                        x IN group_carrier M
                        ==> Y n (s b x) =
                            ring_mul w (u(ring_pow r (chi b) n)) (Y n x)) /\
                 ~(Y n e0 = ring_0 w) /\
                 (!f. f IN S /\ f(group_id M) = ring_0 w /\
                      (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                             x IN group_carrier M
                             ==> f(s b x) =
                                 ring_mul w (u(ring_pow r (chi b) n)) (f x))
                      ==> ?d. d IN ring_carrier r /\
                              !x. x IN group_carrier M
                                  ==> f x = ring_mul w (u d) (Y n x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `n:num`]
    FVECT_HOPF_ORDER_PIECE_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let FVECT_HOPF_ORDER_PIECE_MUL_UNIT = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s e0 chi c (Y:num->V->W) k l.
        DVR r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1
             ==> Y n IN S /\ Y n (group_id M) = ring_0 w /\
                 (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                        x IN group_carrier M
                        ==> Y n (s b x) =
                            ring_mul w (u(ring_pow r (chi b) n)) (Y n x)) /\
                 ~(Y n e0 = ring_0 w) /\
                 (!f. f IN S /\ f(group_id M) = ring_0 w /\
                      (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                             x IN group_carrier M
                             ==> f(s b x) =
                                 ring_mul w (u(ring_pow r (chi b) n)) (f x))
                      ==> ?d. d IN ring_carrier r /\
                              !x. x IN group_carrier M
                                  ==> f x = ring_mul w (u d) (Y n x))) /\
        1 <= k /\ 1 <= l /\ k + l <= CARD(ring_carrier Fq) - 1 /\
        ~(ring_char Fq divides binom(k + l,k))
        ==> ?d. ring_unit r d /\
                !x. x IN group_carrier M
                    ==> ring_mul w (Y k x) (Y l x) =
                        ring_mul w (u d) (Y (k + l) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID(r:A ring) /\ integral_domain r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> MP_TAC(SPEC `k:num` th) THEN MP_TAC(SPEC `l:num` th)
    THEN MP_TAC(SPEC `k + l:num` th)) o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `Y:num->V->W`)) (concl th))) THEN
  REPEAT(ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> (Y:num->V->W) k x IN ring_carrier w /\ Y l x IN ring_carrier w /\
            Y (k + l) x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                          `m:(W->W)->V->V`; `S:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `chi:K->A`; `k:num`; `l:num`;
                 `(Y:num->V->W) k`; `(Y:num->V->W) l`; `(Y:num->V->W) (k + l)`]
    FVECT_HOPF_ORDER_PIECE_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN(X_CHOOSE_THEN `d1:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `k + l:num`;
                 `k:num`; `l:num`; `(Y:num->V->W) (k + l)`;
                 `(Y:num->V->W) k`; `(Y:num->V->W) l`]
    FVECT_HOPF_ORDER_PIECE_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d2:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `c:A`; `k:num`; `l:num`]
    FVECT_JACOBI_TEICHMULLER_GENERATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(fun (asl,w) -> let tm = lhand(rand(lhand w)) in
                   ABBREV_TAC (mk_eq(mk_var("jt",type_of tm), tm))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(jt:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "jt" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (jt:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_UNIT_CONGRUENT THEN
    MAP_EVERY EXISTS_TAC [`ring_char(Fq:K ring)`; `binom(k + l,k)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->W) jt = ring_mul w (u d2) (u d1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:W ring`; `(Y:num->V->W) (k + l) e0`;
                   `(Y:num->V->W) k e0`; `(Y:num->V->W) l e0`;
                   `(u:A->W) jt`; `(u:A->W) d1`; `(u:A->W) d2`]
     (INTEGRAL_DOMAIN_RULE
       `!w y a b U D1 D2:W.
          integral_domain w /\ y IN ring_carrier w /\ a IN ring_carrier w /\
          b IN ring_carrier w /\ U IN ring_carrier w /\
          D1 IN ring_carrier w /\ D2 IN ring_carrier w /\
          ~(y = ring_0 w) /\ ring_mul w a b = ring_mul w D1 y /\
          ring_mul w y U = ring_mul w D2 (ring_mul w a b)
          ==> U = ring_mul w D2 D1`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `d1:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `jt = ring_mul r d2 (d1:A)` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `ring_monomorphism(r,w) (u:A->W)`)) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
    ASM_SMT_TAC[RING_UNIT_MUL_EQ]]);;

let FVECT_HOPF_ORDER_DIGIT_POWER = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s e0 chi c (Y:num->V->W) i.
        DVR r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1
             ==> Y n IN S /\ Y n (group_id M) = ring_0 w /\
                 (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                        x IN group_carrier M
                        ==> Y n (s b x) =
                            ring_mul w (u(ring_pow r (chi b) n)) (Y n x)) /\
                 ~(Y n e0 = ring_0 w) /\
                 (!f. f IN S /\ f(group_id M) = ring_0 w /\
                      (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                             x IN group_carrier M
                             ==> f(s b x) =
                                 ring_mul w (u(ring_pow r (chi b) n)) (f x))
                      ==> ?d. d IN ring_carrier r /\
                              !x. x IN group_carrier M
                                  ==> f x = ring_mul w (u d) (Y n x))) /\
        (ring_char Fq - 1) * ring_char Fq EXP i <= CARD(ring_carrier Fq) - 1
        ==> !a. 1 <= a /\ a <= ring_char Fq - 1
                ==> ?d. ring_unit r d /\
                        !x. x IN group_carrier M
                            ==> Y (a * ring_char Fq EXP i) x =
                                ring_mul w (u d)
                                 (ring_pow w (Y (ring_char Fq EXP i) x) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. 1 <= n /\ n <= CARD(ring_carrier(Fq:K ring)) - 1 /\
          x IN group_carrier M
          ==> (Y:num->V->W) n x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                          `m:(W->W)->V->V`; `S:(V->W)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `p = ring_char(Fq:K ring)` THEN
  SUBGOAL_THEN `~(p EXP i = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a <= p - 1 ==> a * p EXP i <= CARD(ring_carrier(Fq:K ring)) - 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `(p - 1) * p EXP i` THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP i <= CARD(ring_carrier(Fq:K ring)) - 1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[MULT_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  ASM_CASES_TAC `a = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ARITH_RULE `SUC 0 = 1`] THEN
    EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_UNIT_1] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) o
      check (fun th -> concl th = `ring_homomorphism(r,w) (u:A->W)`)) THEN
    SUBGOAL_THEN `(Y:num->V->W) (p EXP i) x IN ring_carrier w` ASSUME_TAC
    THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
           ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Y:num->V->W`;
                 `a * p EXP i`; `p EXP i`] FVECT_HOPF_ORDER_PIECE_MUL_UNIT) THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT2 MULT_CLAUSES)] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
      ASM_REWRITE_TAC[];
      ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC a` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `CARD(ring_carrier(Fq:K ring))`)) (concl th) &&
        not (can (find_term ((=) `Y:num->V->W`)) (concl th)))) THEN
      REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`a * p EXP i + p EXP i`; `p EXP i`] BINOM_SYM) THEN
      REWRITE_TAC[ADD_SUB; LE_ADDR] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC PRIME_NOT_DIVIDES_BINOM_EXACT THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [CONV_TAC NUMBER_RULE;
        REWRITE_TAC[EXP_ADD; EXP_1] THEN
        ONCE_REWRITE_TAC[ARITH_RULE `a * q + q = q * (a + 1)`] THEN
        ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul r (ring_inv r e) (d:A)` THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(Y:num->V->W) (p EXP i) x IN ring_carrier w /\
    Y (SUC a * p EXP i) x IN ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ring_carrier(w:W ring)`))
      (concl th) && can (find_term ((=) `Y:num->V->W`)) (concl th) &&
      not(can (find_term ((=) `S:(V->W)->bool`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0; NOT_SUC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `e:A`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `d:A`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:A->W)(ring_mul r (ring_inv r e) d) =
                ring_mul w (u(ring_inv r e)) (u d) /\
                ring_mul w (u(ring_inv r e)) (u e) = ring_1 w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; MATCH_MP
        RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
      TRANS_TAC EQ_TRANS `(u:A->W)(ring_mul r (ring_inv r e) e)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; MATCH_MP
          RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
        ASM_SIMP_TAC[RING_MUL_LINV; MATCH_MP RING_HOMOMORPHISM_1
          (ASSUME `ring_homomorphism(r,w) (u:A->W)`)]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_pow] THEN
  MP_TAC(ISPECL [`w:W ring`; `(u:A->W)(ring_inv r e)`; `(u:A->W) e`;
                 `(u:A->W) d`; `(Y:num->V->W) (p EXP i) x`;
                 `ring_pow w ((Y:num->V->W) (p EXP i) x) a`;
                 `(Y:num->V->W) (SUC a * p EXP i) x`]
   (RING_RULE
     `!w Ei E D y Ya Z:W.
        Ei IN ring_carrier w /\ E IN ring_carrier w /\ D IN ring_carrier w /\
        y IN ring_carrier w /\ Ya IN ring_carrier w /\ Z IN ring_carrier w /\
        ring_mul w Ei E = ring_1 w /\
        ring_mul w (ring_mul w D Ya) y = ring_mul w E Z
        ==> Z = ring_mul w (ring_mul w Ei D) (ring_mul w y Ya)`)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]);;

let HOPF_ORDER_POW_CLOSED = prove
 (`!r w (u:A->W) (M:V group) m S f n.
        ring_homomorphism(r,w) u /\ hopf_order (r,w) u M m S /\ f IN S
        ==> RESTRICTION (group_carrier M) (\x. ring_pow w (f x) n) IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_1 r:A` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [hopf_order] o check (fun th -> concl th =
        `hopf_order (r,w) (u:A->W) (M:V group) m (S:(V->W)->bool)`)) THEN
    ASM_SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `f:V->W`;
                   `RESTRICTION (group_carrier M)
                      (\x. ring_pow w ((f:V->W) x) n)`; `ring_1 r:A`]
      HOPF_ORDER_POINTWISE_CLOSED) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; ring_pow]]);;

let FVECT_HOPF_ORDER_POWER_RELATION = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s e0 chi c (Y:num->V->W) deg i.
        DVR r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1
             ==> Y n IN S /\ Y n (group_id M) = ring_0 w /\
                 (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                        x IN group_carrier M
                        ==> Y n (s b x) =
                            ring_mul w (u(ring_pow r (chi b) n)) (Y n x)) /\
                 ~(Y n e0 = ring_0 w) /\
                 (!f. f IN S /\ f(group_id M) = ring_0 w /\
                      (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                             x IN group_carrier M
                             ==> f(s b x) =
                                 ring_mul w (u(ring_pow r (chi b) n)) (f x))
                      ==> ?d. d IN ring_carrier r /\
                              !x. x IN group_carrier M
                                  ==> f x = ring_mul w (u d) (Y n x))) /\
        CARD(ring_carrier Fq) = ring_char Fq EXP deg /\ i < deg
        ==> ?delta. delta IN ring_carrier r /\
                    !x. x IN group_carrier M
                        ==> ring_pow w (Y (ring_char Fq EXP i) x)
                                       (ring_char Fq) =
                            ring_mul w (u delta)
                              (Y (ring_char Fq EXP ((i + 1) MOD deg)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ABBREV_TAC `p = ring_char(Fq:K ring)` THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
  ABBREV_TAC `n0 = p EXP ((i + 1) MOD deg)` THEN
  SUBGOAL_THEN
   `!k. k < deg ==> 1 <= p EXP k /\
                    p EXP k <= CARD(ring_carrier(Fq:K ring)) - 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`; EXP_LT_0] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC(ARITH_RULE `a < b ==> a <= b - 1`) THEN
      ASM_REWRITE_TAC[LT_EXP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(i + 1) MOD deg < deg` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p EXP i * p == n0) (mod (CARD(ring_carrier(Fq:K ring)) - 1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN ASM_CASES_TAC `i + 1 < deg` THENL
     [SIMP_TAC[MOD_LT; ASSUME `i + 1 < deg:num`] THEN
      REWRITE_TAC[EXP_ADD; EXP_1; CONG];
      SUBGOAL_THEN `deg = i + 1` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[MOD_REFL; EXP] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXP_ADD; EXP_1] THEN
      MP_TAC(SPEC `p EXP i * p - 1`
        (NUMBER_RULE `!n:num. (n + 1 == 1) (mod n)`)) THEN
      SUBGOAL_THEN `p EXP i * p - 1 + 1 = p EXP i * p` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = n`) THEN
        REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ASM_ARITH_TAC;
        REWRITE_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> MP_TAC(SPEC `n0:num` th) THEN
                         MP_TAC(SPEC `p EXP i` th)) o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `Y:num->V->W`)) (concl th) &&
    can (find_term ((=) `S:(V->W)->bool`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "n0" THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `RESTRICTION (group_carrier M)
       (\x. ring_pow w ((Y:num->V->W) (p EXP i) x) p)` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `n0:num`)) (concl th) &&
    can (find_term ((=) `S:(V->W)->bool`)) (concl th))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_ORDER_POW_CLOSED THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `m:(W->W)->V->V`] THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_REWRITE_TAC[RESTRICTION; GROUP_ID; RING_POW_ZERO] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(s:K->V->V) b x IN group_carrier M` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `(Y:num->V->W) (p EXP i) x IN ring_carrier w /\
        (u:A->W)(ring_pow r (chi(b:K)) (p EXP i)) IN ring_carrier w`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
          MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                                `m:(W->W)->V->V`; `S:(V->W)->bool`] THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_POW]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      TRANS_TAC EQ_TRANS
       `(u:A->W)(ring_pow r (ring_pow r (chi(b:K)) (p EXP i)) p)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(r,w) (u:A->W)`)) THEN
        ASM_SIMP_TAC[RING_POW];
        AP_TERM_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
        MATCH_MP_TAC FVECT_CHARACTER_POW_CONG THEN EXISTS_TAC `Fq:K ring` THEN
        ASM_REWRITE_TAC[]]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `dl:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[RESTRICTION]]);;

let FVECT_JACOBI_TRIVIAL = prove
 (`!(Fq:K ring) (r:A ring) chi c k.
        integral_domain r /\ field Fq /\ FINITE(ring_carrier Fq) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        1 <= k /\ k < CARD(ring_carrier Fq) - 1
        ==> ring_sum r (ring_carrier Fq)
              (\a. ring_sum r (ring_carrier Fq)
                 (\b. ring_mul r
                       (ring_mul r
                         (if a = ring_0 Fq
                          then ring_neg r (ring_mul r c
                            (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                              (\a'. ring_pow r (chi(ring_inv Fq a')) k)))
                          else ring_mul r c (ring_pow r (chi(ring_inv Fq a)) k))
                         (if b = ring_0 Fq
                          then ring_neg r (ring_mul r c
                            (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                              (\b'. ring_pow r (chi(ring_inv Fq b'))
                                      (CARD(ring_carrier Fq) - 1))))
                          else ring_mul r c (ring_pow r (chi(ring_inv Fq b))
                                               (CARD(ring_carrier Fq) - 1))))
                       (ring_pow r (chi(ring_add Fq a b)) k))) =
            ring_neg r (ring_mul r c (ring_of_num r (CARD(ring_carrier Fq))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_FIELD_CARD_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num r (CARD(ring_carrier(Fq:K ring))) =
                ring_add r (ring_of_num r (CARD(ring_carrier Fq) - 1))
                           (ring_1 r:A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q1 = CARD(ring_carrier(Fq:K ring)) - 1` THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
          ==> (chi:K->A) a IN ring_carrier r /\
              chi(ring_inv Fq a) IN ring_carrier r /\
              chi(ring_add Fq a b) IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_INV; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n /\ n < (q1:num)
        ==> ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
              (\a. ring_pow r ((chi:K->A) a) n) = ring_0 r /\
            ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
              (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a')) n) = ring_0 r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!m. ~((q1:num) divides m) ==>
          ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
              (\a. ring_pow r ((chi:K->A) a) m) = ring_0 r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `m:num`]
        FVECT_CHARACTER_SUM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
        (\a. ring_pow r ((chi:K->A) a) ((CARD(ring_carrier Fq) - 2) * n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_DELETE] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC FVECT_CHARACTER_INV_POW THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `CARD(ring_carrier(Fq:K ring)) - 2 = q1 - 1` SUBST1_TAC THENL
       [EXPAND_TAC "q1" THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `?q0. q1 = q0 + 1` (X_CHOOSE_THEN `q0:num` SUBST_ALL_TAC)
      THENL [EXISTS_TAC `q1 - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD_SUB] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
        `!q0 n. (q0 + 1) divides (q0 * n) ==> (q0 + 1) divides n`)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier Fq /\ ~(b = ring_0 Fq)
        ==> ring_pow r ((chi:K->A)(ring_inv Fq b)) q1 = ring_1 r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `ring_inv Fq b:K`;
                   `q1:num`] FVECT_CHARACTER_POW) THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`Fq:K ring`; `ring_inv Fq b:K`]
      FINITE_FIELD_POW_CARD_SUB_1) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
      (\b'. ring_pow r ((chi:K->A)(ring_inv Fq b')) q1) = ring_of_num r q1`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum r (ring_carrier Fq DELETE ring_0 Fq) (\b':K. ring_1 r:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_DELETE];
      ASM_SIMP_TAC[RING_SUM_CONST; FINITE_DELETE; RING_1; CARD_DELETE;
                   RING_0; RING_MUL_RID; RING_OF_NUM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum r (ring_carrier Fq) (\x. ring_pow r ((chi:K->A) x) k) = ring_0 r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `\x. ring_pow r ((chi:K->A) x) k`;
                   `ring_carrier(Fq:K ring)`; `ring_0 Fq:K`]
      RING_SUM_DELETE_ZERO) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; RING_0] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq
        ==> ring_sum r (ring_carrier Fq)
              (\b. ring_pow r ((chi:K->A)(ring_add Fq a b)) k) = ring_0 r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `\b. ring_add Fq (a:K) b`;
                   `\x. ring_pow r ((chi:K->A) x) k`;
                   `ring_carrier(Fq:K ring)`] RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN RULE_ASSUM_TAC BETA_RULE THEN
      ASM_SMT_TAC[RING_ADD_LCANCEL];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (\b. ring_add Fq (a:K) b) (ring_carrier Fq) =
                  ring_carrier Fq` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:K` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD];
        DISCH_TAC THEN EXISTS_TAC `ring_sub Fq y (a:K)` THEN
        ASM_SIMP_TAC[RING_SUB] THEN
        MP_TAC(ISPECL [`Fq:K ring`; `a:K`; `y:K`]
          (RING_RULE `!r a y:A. a IN ring_carrier r /\ y IN ring_carrier r
                        ==> y = ring_add r a (ring_sub r y a)`)) THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq
        ==> ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
              (\b. ring_pow r ((chi:K->A)(ring_add Fq a b)) k) =
            ring_neg r (ring_pow r (chi a) k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\b. ring_pow r ((chi:K->A)(ring_add Fq a b)) k`;
                   `ring_carrier(Fq:K ring)`; `ring_0 Fq:K`]
                     RING_SUM_DELETE) THEN
    ASM_SIMP_TAC[RING_0; RING_POW; RING_ADD_RZERO] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_LZERO THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq
        ==> ring_sum r (ring_carrier Fq)
              (\b. ring_mul r
                    (if b = ring_0 Fq then ring_neg r (ring_1 r)
                     else ring_mul r c
                            (ring_pow r ((chi:K->A)(ring_inv Fq b)) q1))
                    (ring_pow r (chi(ring_add Fq a b)) k)) =
            ring_neg r (ring_mul r (ring_add r (ring_1 r) c)
                                   (ring_pow r (chi a) k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_carrier Fq = ring_0 Fq INSERT
        (ring_carrier Fq DELETE ring_0 (Fq:K ring))`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
      THENL [ASM_SIMP_TAC[INSERT_DELETE; RING_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_DELETE; IN_DELETE;
                   RING_ADD_RZERO] THEN
      SUBGOAL_THEN
       `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
          (\b. ring_mul r
                (if b = ring_0 Fq then ring_neg r (ring_1 r)
                 else ring_mul r c
                        (ring_pow r ((chi:K->A)(ring_inv Fq b)) q1))
                (ring_pow r (chi(ring_add Fq a b)) k)) =
        ring_mul r c (ring_neg r (ring_pow r (chi a) k))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_mul r c (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
            (\b. ring_pow r ((chi:K->A)(ring_add Fq a b)) k))` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
        W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_POW; RING_ADD];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN
        REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `c:A`; `ring_pow r ((chi:K->A) a) k`]
       (RING_RULE `!r c y:A. c IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_add r (ring_mul r (ring_neg r (ring_1 r)) y)
                         (ring_mul r c (ring_neg r y)) =
              ring_neg r (ring_mul r (ring_add r (ring_1 r) c) y)`)) THEN
      ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
      (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a')) k) = ring_0 r`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SIMP_TAC[RING_MUL_RZERO; ASSUME `(c:A) IN ring_carrier r`; RING_NEG_0] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (ring_carrier Fq)
      (\a. ring_mul r
            (if a = ring_0 Fq then ring_0 r
             else ring_mul r c (ring_pow r ((chi:K->A)(ring_inv Fq a)) k))
            (ring_neg r (ring_mul r (ring_add r (ring_1 r) c)
                                    (ring_pow r (chi a) k))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP th (ASSUME `(a:K) IN ring_carrier Fq`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_neg r (ring_1 r):A`)) (concl th))) THEN
    ABBREV_TAC `A = if a = ring_0 Fq then ring_0 r
                  else ring_mul r c
                    (ring_pow r ((chi:K->A)(ring_inv Fq a)) k)` THEN
    SUBGOAL_THEN `(A:A) IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "A" THEN COND_CASES_TAC THENL
       [REWRITE_TAC[RING_0];
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_POW THEN FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [COND_CASES_TAC THENL
         [MATCH_MP_TAC RING_NEG THEN REWRITE_TAC[RING_1];
          MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_POW THEN FIRST_ASSUM MATCH_MP_TAC THEN
          MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC RING_POW THEN FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [COND_CASES_TAC THENL
       [MATCH_MP_TAC RING_NEG THEN REWRITE_TAC[RING_1];
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_POW THEN FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC RING_POW THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(fun (asl,w') -> MP_TAC(ISPECL [`r:A ring`; rand(lhand w');
     `ring_carrier(Fq:K ring)`; `ring_0 Fq:K`] RING_SUM_DELETE_ZERO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN BETA_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_1];
      MATCH_MP_TAC RING_POW THEN REWRITE_TAC[RING_0]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
      (\a:K. ring_neg r (ring_mul r (ring_add r (ring_1 r) c) c):A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(chi:K->A)(ring_inv Fq a) IN ring_carrier r /\
                  chi a IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r ((chi:K->A)(ring_inv Fq a)) (chi a) = ring_1 r`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(chi:K->A)(ring_mul Fq (ring_inv Fq a) a)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_INV];
        ASM_SIMP_TAC[RING_MUL_LINV; FIELD_UNIT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r ((chi:K->A)(ring_inv Fq a)) k)
                 (ring_pow r (chi a) k) = ring_1 r`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`;
                   `ring_pow r ((chi:K->A)(ring_inv Fq a)) k`;
                   `ring_pow r ((chi:K->A) a) k`]
     (RING_RULE
       `!r c X Y:A. c IN ring_carrier r /\ X IN ring_carrier r /\
                    Y IN ring_carrier r /\ ring_mul r X Y = ring_1 r
          ==> ring_mul r (ring_mul r c X)
                (ring_neg r (ring_mul r (ring_add r (ring_1 r) c) Y)) =
              ring_neg r (ring_mul r (ring_add r (ring_1 r) c) c)`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A`; `ring_of_num r q1:A`]
   (RING_RULE
     `!r c Q:A. c IN ring_carrier r /\ Q IN ring_carrier r /\
                ring_mul r c Q = ring_1 r
        ==> ring_mul r Q (ring_neg r (ring_mul r (ring_add r (ring_1 r) c) c)) =
            ring_neg r (ring_mul r c (ring_add r Q (ring_1 r)))`)) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_CONST o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE] THEN MATCH_MP_TAC RING_NEG THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CARD_DELETE; RING_0]);;

let FVECT_HOPF_ORDER_DELTA_DIVIDES = prove
 (`!r w (u:A->W) (M:V group) m S (Fq:K ring) s e0 chi c (Y:num->V->W) deg i
    delta.
        DVR r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1
             ==> Y n IN S /\ Y n (group_id M) = ring_0 w /\
                 (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                        x IN group_carrier M
                        ==> Y n (s b x) =
                            ring_mul w (u(ring_pow r (chi b) n)) (Y n x)) /\
                 ~(Y n e0 = ring_0 w) /\
                 (!f. f IN S /\ f(group_id M) = ring_0 w /\
                      (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                             x IN group_carrier M
                             ==> f(s b x) =
                                 ring_mul w (u(ring_pow r (chi b) n)) (f x))
                      ==> ?d. d IN ring_carrier r /\
                              !x. x IN group_carrier M
                                  ==> f x = ring_mul w (u d) (Y n x))) /\
        CARD(ring_carrier Fq) = ring_char Fq EXP deg /\ i < deg /\
        ~(ring_char Fq = 2) /\ delta IN ring_carrier r /\
        (!x. x IN group_carrier M
             ==> ring_pow w (Y (ring_char Fq EXP i) x) (ring_char Fq) =
                 ring_mul w (u delta)
                   (Y (ring_char Fq EXP ((i + 1) MOD deg)) x))
        ==> ring_divides r delta (ring_of_num r (ring_char Fq))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID(r:A ring) /\ integral_domain r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Y:num->V->W`;
                 `i:num`] FVECT_HOPF_ORDER_DIGIT_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = ring_char(Fq:K ring)` THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP i = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p EXP i * p <= p EXP deg` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
    REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p - 1) * p EXP i + p EXP i = p EXP i * p` ASSUME_TAC THENL
   [SUBGOAL_THEN `p EXP i * p = p EXP i * SUC(p - 1)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN MESON_TAC[ADD_SYM; MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p - 1) * p EXP i <= p EXP deg - 1` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(p - 1) * p EXP i + p EXP i = p EXP i * p`;
      `p EXP i * p <= p EXP deg`; `~(p EXP i = 0)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `nu = p EXP ((i + 1) MOD deg)` THEN
  SUBGOAL_THEN `(i + 1) MOD deg < deg` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= nu /\ nu <= CARD(ring_carrier(Fq:K ring)) - 1 /\
                1 <= p EXP i /\ p EXP i <= CARD(ring_carrier Fq) - 1 /\
                1 <= (p - 1) * p EXP i /\
                (p - 1) * p EXP i <= CARD(ring_carrier Fq) - 1`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "nu" THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0; EXP_EQ_0] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `a < b ==> a <= b - 1`) THEN
    ASM_REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> MP_TAC(SPEC `nu:num` th) THEN
                         MP_TAC(SPEC `(p - 1) * p EXP i` th) THEN
                         MP_TAC(SPEC `p EXP i` th)) o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `Y:num->V->W`)) (concl th) &&
    can (find_term ((=) `S:(V->W)->bool`)) (concl th))) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> (Y:num->V->W) (p EXP i) x IN ring_carrier w /\
            Y ((p - 1) * p EXP i) x IN ring_carrier w /\
            Y nu x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                          `m:(W->W)->V->V`; `S:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> ring_mul w ((Y:num->V->W) (p EXP i) x) (Y ((p - 1) * p EXP i) x) =
            ring_mul w ((u:A->W)(ring_mul r d1 delta)) (Y nu x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `delta:A`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `d1:A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_pow w ((Y:num->V->W) (p EXP i) x) p =
      ring_mul w (Y (p EXP i) x) (ring_pow w (Y (p EXP i) x) (p - 1))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `p = SUC(p - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`); RING_UNIT_IN_CARRIER] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `(Y:num->V->W) (p EXP i) x`;
                   `ring_pow w ((Y:num->V->W) (p EXP i) x) (p - 1)`;
                   `(u:A->W) d1`; `(u:A->W) delta`; `(Y:num->V->W) nu x`]
     (RING_RULE
       `!w y Yp D1 D Z:W.
          y IN ring_carrier w /\ Yp IN ring_carrier w /\
          D1 IN ring_carrier w /\ D IN ring_carrier w /\ Z IN ring_carrier w /\
          ring_mul w y Yp = ring_mul w D Z
          ==> ring_mul w y (ring_mul w D1 Yp) =
              ring_mul w (ring_mul w D1 D) Z`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!J. ~(J = 0) /\ (J == nu) (mod (CARD(ring_carrier(Fq:K ring)) - 1))
        ==> ring_divides r delta
             (ring_sum r (ring_carrier Fq)
       (\a. ring_sum r (ring_carrier Fq)
          (\b. ring_mul r
                (ring_mul r
                  (if a = ring_0 Fq
                   then ring_neg r (ring_mul r c
                     (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                       (\a'. ring_pow r ((chi:K->A)(ring_inv Fq a'))
                        (p EXP i))))
                   else ring_mul r c
                     (ring_pow r (chi(ring_inv Fq a)) (p EXP i)))
                  (if b = ring_0 Fq
                   then ring_neg r (ring_mul r c
                     (ring_sum r (ring_carrier Fq DELETE ring_0 Fq)
                       (\b'. ring_pow r (chi(ring_inv Fq b'))
                        ((p - 1) * p EXP i))))
                   else ring_mul r c
                     (ring_pow r (chi(ring_inv Fq b)) ((p - 1) * p EXP i))))
                (ring_pow r (chi(ring_add Fq a b)) (J)))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `J:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `J:num`;
                   `p EXP i`; `(p - 1) * p EXP i`; `(Y:num->V->W) nu`;
                   `(Y:num->V->W) (p EXP i)`;
                   `(Y:num->V->W) ((p - 1) * p EXP i)`]
      FVECT_HOPF_ORDER_PIECE_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FVECT_CHARACTER_POW_CONG THEN EXISTS_TAC `Fq:K ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(J == nu) (mod (CARD(ring_carrier(Fq:K ring)) - 1))` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN(X_CHOOSE_THEN `d2:A` STRIP_ASSUME_TAC)] THEN
    W(fun (asl,w') -> let tm = rand w' in
                      ABBREV_TAC (mk_eq(mk_var("jt",type_of tm),tm))) THEN
    SUBGOAL_THEN `(jt:A) IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "jt" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A->W) jt = ring_mul w (u d2) (u(ring_mul r d1 delta))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`w:W ring`; `(Y:num->V->W) nu e0`;
                     `(Y:num->V->W) (p EXP i) e0`;
                     `(Y:num->V->W) ((p - 1) * p EXP i) e0`;
                     `(u:A->W) jt`; `(u:A->W) (ring_mul r d1 delta)`;
                     `(u:A->W) d2`]
       (INTEGRAL_DOMAIN_RULE
         `!w y a b U E D2:W.
            integral_domain w /\ y IN ring_carrier w /\ a IN ring_carrier w /\
            b IN ring_carrier w /\ U IN ring_carrier w /\
            E IN ring_carrier w /\ D2 IN ring_carrier w /\
            ~(y = ring_0 w) /\ ring_mul w a b = ring_mul w E y /\
            ring_mul w y U = ring_mul w D2 (ring_mul w a b)
            ==> U = ring_mul w D2 E`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `jt = ring_mul r d2 (ring_mul r d1 (delta:A))` SUBST1_TAC
    THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `ring_monomorphism(r,w) (u:A->W)`)) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER; MATCH_MP
        RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
      MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_DIVIDES_LMUL THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (c:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_of_num r (CARD(ring_carrier(Fq:K ring)) - 1):A` THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_CASES_TAC `deg = 1` THENL
   [SUBGOAL_THEN `i = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `deg = 1`)) THEN
    SUBGOAL_THEN `nu = 1` SUBST_ALL_TAC THENL
     [EXPAND_TAC "nu" THEN REWRITE_TAC[MOD_1; EXP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `c:A`; `1`]
      FVECT_JACOBI_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LE_REFL; EXP_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `delta:A`)) (concl th) &&
      can (find_term ((=) `ring_inv(Fq:K ring)`)) (concl th))) THEN
    REWRITE_TAC[EXP; MULT_CLAUSES; ARITH_EQ; CONG] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_neg r (ring_mul r c (ring_of_num r p)):A` THEN
    ASM_REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_OF_NUM] THEN
    EXISTS_TAC `ring_neg r (ring_of_num r (p - 1)):A` THEN
    ASM_SIMP_TAC[RING_NEG; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`; `ring_of_num r p:A`;
                   `ring_of_num r (p - 1):A`]
     (RING_RULE `!r c P Q:A. c IN ring_carrier r /\ P IN ring_carrier r /\
                   Q IN ring_carrier r /\ ring_mul r c Q = ring_1 r
                   ==> P = ring_mul r (ring_neg r (ring_mul r c P))
                                      (ring_neg r Q)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_mul r (c:A)
                   (ring_of_num r (CARD(ring_carrier(Fq:K ring)) - 1)) =
                 ring_1 r` THEN
    ASM_REWRITE_TAC[EXP_1; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP i + (p - 1) * p EXP i = p EXP (i + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_ADD; EXP_1] THEN
    UNDISCH_TAC `(p - 1) * p EXP i + p EXP i = p EXP i * p` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * p EXP i <= (p - 1) * p EXP i` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `p EXP i < p EXP deg - 1 /\ (p - 1) * p EXP i < p EXP deg - 1`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `i = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `p * p <= p EXP deg` MP_TAC THENL
       [SUBGOAL_THEN `p * p = p EXP 2` SUBST1_TAC THENL
         [REWRITE_TAC[EXP_2]; ALL_TAC] THEN
        REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `3 * p <= p * p` MP_TAC THENL
       [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[EXP; MULT_CLAUSES] THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `p <= p EXP i` MP_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
        REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`(p - 1) * p EXP i + p EXP i = p EXP i * p`;
        `p EXP i * p <= p EXP deg`; `~(p EXP i = 0)`;
        `2 * p EXP i <= (p - 1) * p EXP i`; `3 <= p`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fq:K ring`; `r:A ring`; `chi:K->A`; `c:A`;
                 `ring_pow r (ring_of_num r p) 2:A`; `p EXP i`;
                 `(p - 1) * p EXP i`] FVECT_JACOBI_CONGRUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p EXP (i + 1) = p * p EXP i` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_ADD; EXP_1] THEN MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_POW_SUB_SQUARE THEN
    ASM_SIMP_TAC[RING_ADD] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(fun (asl,w') -> let tm = lhand(rand(lhand w')) in
                    ABBREV_TAC (mk_eq(mk_var("jt",type_of tm),tm))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `i:num`] BINOM_PRIME_POWER_CARRY) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `bbf = binom(p EXP (i + 1) - 1,p EXP i - 1)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `bbf:num`; `jt:A`]
    DVR_PRIME_TIMES_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "jt" THEN REWRITE_TAC[RING_SUM];
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p EXP i + (p - 1) * p EXP i` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `delta:A`)) (concl th) &&
    can (find_term ((=) `ring_inv(Fq:K ring)`)) (concl th))) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "nu" THEN ASM_CASES_TAC `i + 1 < deg` THENL
     [SIMP_TAC[MOD_LT; ASSUME `i + 1 < deg:num`] THEN REWRITE_TAC[CONG];
      SUBGOAL_THEN `deg = i + 1` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[MOD_REFL; EXP] THEN
      MP_TAC(SPEC `p EXP (i + 1) - 1`
        (NUMBER_RULE `!n:num. (n + 1 == 1) (mod n)`)) THEN
      SUBGOAL_THEN `p EXP (i + 1) - 1 + 1 = p EXP (i + 1)` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = n`) THEN
        REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC;
        REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `ring_mul r (ring_of_num r p) (v:A)` THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_UNIT_IN_CARRIER] THEN
  EXISTS_TAC `ring_inv r (v:A)` THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; GSYM RING_MUL_ASSOC;
               RING_MUL_RINV; RING_MUL_RID; RING_OF_NUM]);;

let FVECT_HOPF_ORDER_GENERATION = prove
 (`!r w (u:A->W) (M:V group) m S S' (Fq:K ring) s e0 chi c (Y':num->V->W)
    deg.
        DVR r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S' /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S'
               ==> RESTRICTION (group_carrier M) (f o s a) IN S') /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1
             ==> Y' n IN S' /\ Y' n (group_id M) = ring_0 w /\
                 (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                        x IN group_carrier M
                        ==> Y' n (s b x) =
                            ring_mul w (u(ring_pow r (chi b) n)) (Y' n x)) /\
                 ~(Y' n e0 = ring_0 w) /\
                 (!f. f IN S' /\ f(group_id M) = ring_0 w /\
                      (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                             x IN group_carrier M
                             ==> f(s b x) =
                                 ring_mul w (u(ring_pow r (chi b) n)) (f x))
                      ==> ?d. d IN ring_carrier r /\
                              !x. x IN group_carrier M
                                  ==> f x = ring_mul w (u d) (Y' n x))) /\
        hopf_order (r,w) u M m S /\
        CARD(ring_carrier Fq) = ring_char Fq EXP deg /\
        (!i. i < deg ==> Y' (ring_char Fq EXP i) IN S)
        ==> !n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1 ==> Y' n IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ABBREV_TAC `p = ring_char(Fq:K ring)` THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = index p n` THEN
  SUBGOAL_THEN `(p EXP v) divides n /\ ~((p EXP (v + 1)) divides n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[EXP_INDEX_DIVIDES; PRIMEPOW_DIVIDES_INDEX]
    THEN MAP_EVERY UNDISCH_TAC [`1 <= n`; `2 <= p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP v <= n` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE o check (fun th ->
      concl th = `(p EXP v) divides n`)) THEN
    UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:num) < deg` ASSUME_TAC THENL
   [SUBGOAL_THEN `p EXP v < p EXP deg` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`p EXP v <= n`; `n <= CARD(ring_carrier(Fq:K ring)) - 1`;
        `1 <= n`] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      REWRITE_TAC[LT_EXP] THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = p EXP v` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n - p EXP v /\ 1 <= p EXP v /\ n - p EXP v < n /\
                (n - p EXP v) + p EXP v = n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`p EXP v <= n`; `~(n = p EXP v)`; `1 <= n`] THEN
    SUBGOAL_THEN `~(p EXP v = 0)` MP_TAC THENL
     [REWRITE_TAC[EXP_EQ_0] THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S':(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Y':num->V->W`;
                 `n - p EXP v`; `p EXP v`] FVECT_HOPF_ORDER_PIECE_MUL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `n <= CARD(ring_carrier(Fq:K ring)) - 1` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `p EXP v`] BINOM_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC PRIME_NOT_DIVIDES_BINOM_EXACT THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(Y':num->V->W) (n - p EXP v) IN S /\ Y' (p EXP v) IN S`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `n - p EXP v` o check (fun th ->
        is_forall(concl th) && free_in `n:num` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `n <= CARD(ring_carrier(Fq:K ring)) - 1` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Y':num->V->W) n IN S'` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `Y':num->V->W`)) (concl th) &&
      can (find_term ((=) `S':(V->W)->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`;
                 `(Y':num->V->W) (n - p EXP v)`; `(Y':num->V->W) (p EXP v)`;
                 `ring_inv r e:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`;
                 `RESTRICTION (group_carrier M)
                   (\x. ring_mul w ((Y':num->V->W) (n - p EXP v) x)
                                   (Y' (p EXP v) x))`;
                 `RESTRICTION (group_carrier M)
                   (\x. ring_mul w ((Y':num->V->W) (n - p EXP v) x)
                                   (Y' (p EXP v) x))`;
                 `ring_inv r e:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(M:V group)` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOPF_ORDER_EXTENSIONAL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`;
                          `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `e:A`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(Y':num->V->W) n x IN ring_carrier w` ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                          `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->W)(ring_inv r e) IN ring_carrier w /\
                (u:A->W) e IN ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
  SUBGOAL_THEN `ring_mul w ((u:A->W)(ring_inv r e)) (u e) = ring_1 w`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`)); RING_INV;
      RING_UNIT_IN_CARRIER; RING_MUL_LINV; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
    ASM_SIMP_TAC[RING_MUL_LID]]);;

let FVECT_HOPF_ORDER_DECOMPOSITION = prove
 (`!r w (u:A->W) (M:V group) m S S' (Fq:K ring) s e0 chi c (Y':num->V->W).
        DVR r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S' /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S'
               ==> RESTRICTION (group_carrier M) (f o s a) IN S') /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1
             ==> Y' n IN S' /\ Y' n (group_id M) = ring_0 w /\
                 (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                        x IN group_carrier M
                        ==> Y' n (s b x) =
                            ring_mul w (u(ring_pow r (chi b) n)) (Y' n x)) /\
                 ~(Y' n e0 = ring_0 w) /\
                 (!f. f IN S' /\ f(group_id M) = ring_0 w /\
                      (!b x. b IN ring_carrier Fq /\ ~(b = ring_0 Fq) /\
                             x IN group_carrier M
                             ==> f(s b x) =
                                 ring_mul w (u(ring_pow r (chi b) n)) (f x))
                      ==> ?d. d IN ring_carrier r /\
                              !x. x IN group_carrier M
                                  ==> f x = ring_mul w (u d) (Y' n x))) /\
        hopf_order (r,w) u M m S /\
        (!n. 1 <= n /\ n <= CARD(ring_carrier Fq) - 1 ==> Y' n IN S)
        ==> S' SUBSET S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID(r:A ring) /\ integral_domain r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                          `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_FIELD_CARD_GE_2]; ALL_TAC] THEN
  ABBREV_TAC `q1 = CARD(ring_carrier(Fq:K ring)) - 1` THEN
  SUBGOAL_THEN
   `!e. e < q1
        ==> ?d. d IN ring_carrier r /\
                !x. x IN group_carrier M
                    ==> ring_sub w
                          (ring_mul w (u c)
                             (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                               (\a. ring_mul w (u(ring_pow r
                                                  ((chi:K->A)(ring_inv Fq a))
                                                  e))
                                               ((f:V->W)(s a x)))))
                          (ring_mul w (u c)
                             (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                               (\a. ring_mul w (u(ring_pow r
                                                  ((chi:K->A)(ring_inv Fq a))
                                                  e))
                                               ((f:V->W)(s a (group_id M)))))) =
                        ring_mul w (u d)
                          ((Y':num->V->W) (if e = 0 then q1 else e) x)`
  MP_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S':(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `chi:K->A`; `c:A`; `e:num`; `f:V->W`]
      FVECT_HOPF_ORDER_PIECE_PROJECTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `if e = 0 then q1 else e` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `Y':num->V->W`)) (concl th) &&
      can (find_term ((=) `S':(V->W)->bool`)) (concl th))) THEN
    ANTS_TAC THENL
     [COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
      UNDISCH_TAC `(e:num) < q1` THEN
      UNDISCH_TAC `2 <= CARD(ring_carrier(Fq:K ring))` THEN
      EXPAND_TAC "q1" THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
      `RESTRICTION (group_carrier(M:V group)) (\x. ring_sub w
                          (ring_mul w (u c)
                             (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                               (\a. ring_mul w (u(ring_pow r
                                                  ((chi:K->A)(ring_inv Fq a))
                                                  e))
                                               ((f:V->W)(s a x)))))
                          (ring_mul w (u c)
                             (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                               (\a. ring_mul w (u(ring_pow r
                                                  ((chi:K->A)(ring_inv Fq a))
                                                  e))
                                               ((f:V->W)(s a (group_id
                                                              M)))))))` o last o
                                                 CONJUNCTS) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `!x. x IN group_carrier(M:V group)
            ==> ring_mul w (u c)
                 (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                   (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) e))
                                   ((f:V->W)((s:K->V->V) a x)))) IN
                                     ring_carrier w`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[RING_SUM]];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[GROUP_ID] THEN
        MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[GROUP_ID];
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(s:K->V->V) b x IN group_carrier M` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`b:K`; `x:V`] o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
          can (find_term ((=) `ring_inv(Fq:K ring)`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC FVECT_CHARACTER_POW_CONG THEN EXISTS_TAC `Fq:K ring` THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[CONG; MOD_REFL; MOD_0]];
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `ddf:num->A`) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S':(V->W)->bool`; `f:V->W`]
    HOPF_ORDER_COUNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_homomorphism:(V group#V group)->(V->V)->bool`))
        (concl th))) THEN
    ASM_SIMP_TAC[group_homomorphism];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier Fq ==> (chi:K->A)(ring_inv Fq a) IN
     ring_carrier r) /\
    (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
           ==> chi(ring_inv Fq (ring_mul Fq a b)) =
               ring_mul r (chi(ring_inv Fq a)) (chi(ring_inv Fq b))) /\
    chi(ring_inv Fq (ring_1 Fq)) = ring_1 r /\
    (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
           ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\
           chi(ring_inv Fq a) = chi(ring_inv Fq b)
           ==> a = b)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[RING_INV_MUL; RING_INV];
      ASM_REWRITE_TAC[RING_INV_1];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_inv Fq (a:K) = ring_inv Fq b` MP_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && is_eq(snd(dest_imp(snd(strip_forall
          (concl th))))) && can (find_term ((=) `chi:K->A`)) (concl th) &&
          not(can (find_term ((=) `ring_inv(Fq:K ring)`)) (concl th)) &&
          length(fst(strip_forall(concl th))) = 2 &&
          not(can (find_term ((=) `ring_mul(Fq:K ring)`)) (concl th)) &&
          not(can (find_term ((=) `ring_add(Fq:K ring)`)) (concl th)))) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0];
        DISCH_THEN(MP_TAC o AP_TERM `ring_inv(Fq:K ring)`) THEN
        ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> ring_sum w {e | e < q1} (\e. ring_mul w (u c)
            (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
              (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) e))
                              ((f:V->W)((s:K->V->V) a x))))) = (f:V->W) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "q1" THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`; `Fq:K ring`;
      `s:K->V->V`; `\a. (chi:K->A)(ring_inv Fq a)`; `c:A`; `f:V->W`; `x:V`]
     FVECT_PROJECTOR_SUM)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e x. x IN group_carrier(M:V group) ==> ring_mul w (u c)
            (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
              (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) e))
                              ((f:V->W)((s:K->V->V) a x)))) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
       EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
       REWRITE_TAC[RING_SUM]]);
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (S:(V->W)->bool)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier(M:V group)`;
                 `S:(V->W)->bool`; `{e:num | e < q1}`;
                 `\e. (Y':num->V->W) (if e = 0 then q1 else e)`;
                 `RESTRICTION (group_carrier M)
                    (\x. ring_sub w ((f:V->W) x) (f(group_id M)))`;
                 `ddf:num->A`] FUNCTION_FINITE_SPAN_IN_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; RESTRICTION_IN_EXTENSIONAL; IN_ELIM_THM]
    THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
      UNDISCH_TAC `(i:num) < q1` THEN
      UNDISCH_TAC `2 <= CARD(ring_carrier(Fq:K ring))` THEN
      EXPAND_TAC "q1" THEN ARITH_TAC;
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBST1_TAC(SYM(ASSUME `(f:V->W)(group_id M) = u(a0:A)`)) THEN
    TRANS_TAC EQ_TRANS `ring_sum w {e | e < q1} (\e. ring_sub w
             (ring_mul w (u c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) e))
                                  ((f:V->W)((s:K->V->V) a x)))))
             (ring_mul w (u c)
                (ring_sum w (ring_carrier Fq DELETE ring_0 Fq)
                  (\a. ring_mul w (u(ring_pow r ((chi:K->A)(ring_inv Fq a)) e))
                                  ((f:V->W)((s:K->V->V) a
                                            (group_id M)))))))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; GROUP_ID]; DISCH_THEN SUBST1_TAC] THEN
      BINOP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (aconv `{e:num | e < q1}`)) (concl th))) THEN
      ASM_REWRITE_TAC[GROUP_ID];
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `ddf:num->A`))
          (concl th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`;
                   `RESTRICTION (group_carrier M)
                      (\x. ring_sub w ((f:V->W) x) (f(group_id M)))`;
                   `RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a0)`;
                   `ring_1 r:A`] HOPF_ORDER_POINTWISE_CLOSED) THEN
    ASM_SIMP_TAC[RING_1] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(M:V group)` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_ORDER_EXTENSIONAL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`;
                            `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_ID] THEN
      MATCH_MP_TAC(RING_RULE
       `!w x y:W. x IN ring_carrier w /\ y IN ring_carrier w
                  ==> ring_add w (ring_sub w x y) y = x`) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]]);;

let FVECT_HOPF_ORDER_UNIQUE_STABLE = prove
 (`!r w (u:A->W) (M:V group) m S S' (Fq:K ring) s e0 chi c.
        DVR r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m S /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S
               ==> RESTRICTION (group_carrier M) (f o s a) IN S) /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        c IN ring_carrier r /\
        ring_mul r c (ring_of_num r (CARD(ring_carrier Fq) - 1)) = ring_1 r /\
        hopf_order (r,w) u M m S' /\
        (!a f. a IN ring_carrier Fq /\ ~(a = ring_0 Fq) /\ f IN S'
               ==> RESTRICTION (group_carrier M) (f o s a) IN S') /\
        ~(ring_char Fq = 2) /\ S SUBSET S'
        ==> S = S'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID(r:A ring) /\ integral_domain r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->W)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`]
    FVECT_HOPF_ORDER_GENERATOR_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `Y:num->V->W`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S':(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`]
    FVECT_HOPF_ORDER_GENERATOR_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `Y':num->V->W`)] THEN
  MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `deg:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN
   `!n. 1 <= n /\ n <= CARD(ring_carrier(Fq:K ring)) - 1
        ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                !x. x IN group_carrier M
                    ==> (Y:num->V->W) n x =
                        ring_mul w ((u:A->W) d) ((Y':num->V->W) n x)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `Y:num->V->W`)) (concl th) &&
      can (find_term ((=) `S:(V->W)->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `Y':num->V->W`)) (concl th) &&
      can (find_term ((=) `S':(V->W)->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(Y:num->V->W) n` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:V->W` &&
      can (find_term ((=) `S':(V->W)->bool`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(S:(V->W)->bool) SUBSET S'`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e0:V` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `Y':num->V->W`)) (concl th) &&
      can (find_term ((=) `ring_0 r:A`)) (concl th))) THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`)] THEN
    SUBGOAL_THEN `ring_mul w (ring_0 w) ((Y':num->V->W) n e0) = ring_0 w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_LZERO THEN
      MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                            `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `ccf:num->A`)] THEN
  SUBGOAL_THEN
   `!i. i < deg
        ==> ?dl dl'. dl IN ring_carrier r /\ dl' IN ring_carrier r /\
              (!x. x IN group_carrier M
                   ==> ring_pow w ((Y:num->V->W) (ring_char(Fq:K ring) EXP i) x)
                                  (ring_char Fq) =
                       ring_mul w ((u:A->W) dl)
                         (Y (ring_char Fq EXP ((i + 1) MOD deg)) x)) /\
              (!x. x IN group_carrier M
                   ==> ring_pow w ((Y':num->V->W) (ring_char Fq EXP i) x)
                                  (ring_char Fq) =
                       ring_mul w (u dl')
                         (Y' (ring_char Fq EXP ((i + 1) MOD deg)) x))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Y:num->V->W`;
                   `deg:num`; `i:num`] FVECT_HOPF_ORDER_POWER_RELATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `dl:A` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S':(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Y':num->V->W`;
                   `deg:num`; `i:num`] FVECT_HOPF_ORDER_POWER_RELATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `dl':A` STRIP_ASSUME_TAC)] THEN
    MAP_EVERY EXISTS_TAC [`dl:A`; `dl':A`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `dl:num->A` (X_CHOOSE_TAC `dl':num->A`))] THEN
  ABBREV_TAC `p = ring_char(Fq:K ring)` THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < deg ==> 1 <= p EXP i /\
                    p EXP i <= CARD(ring_carrier(Fq:K ring)) - 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`; EXP_LT_0] THEN
      UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `p EXP deg = CARD(ring_carrier(Fq:K ring))`)) THEN
      MATCH_MP_TAC(ARITH_RULE `a < b ==> a <= b - 1`) THEN
      REWRITE_TAC[LT_EXP] THEN UNDISCH_TAC `3 <= p` THEN
      UNDISCH_TAC `(i:num) < deg` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < deg ==> ring_divides r ((dl:num->A) i) (ring_of_num r p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                   `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`; `Y:num->V->W`;
                   `deg:num`; `i:num`; `(dl:num->A) i`]
      FVECT_HOPF_ORDER_DELTA_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `dl:num->A`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < deg
        ==> ring_mul r (ring_pow r ((ccf:num->A)(p EXP i)) p) ((dl':num->A) i) =
            ring_mul r ((dl:num->A) i) (ccf(p EXP ((i + 1) MOD deg)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ABBREV_TAC `nu = p EXP ((i + 1) MOD deg)` THEN
    SUBGOAL_THEN `1 <= nu /\ nu <= CARD(ring_carrier(Fq:K ring)) - 1`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "nu" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `(i:num) < deg` THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `1 <= p EXP i`)) (concl th)))
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `p EXP i` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ccf:num->A`)) (concl th) &&
      can (find_term ((=) `Y':num->V->W`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `nu:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ccf:num->A`)) (concl th) &&
      can (find_term ((=) `Y':num->V->W`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `dl:num->A`)) (concl th) &&
      can (find_term ((=) `dl':num->A`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `~((Y':num->V->W) nu e0 = ring_0 w)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `nu:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `Y':num->V->W`))
          (concl th) &&
        can (find_term ((=) `S':(V->W)->bool`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(Y':num->V->W) (p EXP i) e0 IN ring_carrier w /\
      (Y':num->V->W) nu e0 IN ring_carrier w`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                            `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `nu:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `Y':num->V->W`))
          (concl th) &&
        can (find_term ((=) `S':(V->W)->bool`)) (concl th))) THEN
      FIRST_ASSUM(MP_TAC o SPEC `p EXP i` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `Y':num->V->W`))
          (concl th) &&
        can (find_term ((=) `S':(V->W)->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> FIRST_X_ASSUM(MP_TAC o SPEC `e0:V` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) t)) (concl th))))
     [`(dl':num->A) i`; `(dl:num->A) i`; `(ccf:num->A) nu`;
      `(ccf:num->A) (p EXP i)`] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(u:A->W)((ccf:num->A)(p EXP i)) IN ring_carrier w /\
                  u(ccf nu) IN ring_carrier w /\
                  u((dl:num->A) i) IN ring_carrier w /\
                  u((dl':num->A) i) IN ring_carrier w`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow w (ring_mul w ((u:A->W)(ccf(p EXP i)))
                            ((Y':num->V->W) (p EXP i) e0)) p =
      ring_mul w (ring_pow w (u(ccf(p EXP i))) p)
        (ring_pow w (Y' (p EXP i) e0) p)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism] o
      check (fun th -> concl th = `ring_monomorphism(r,w) (u:A->W)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`); MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(r,w) (u:A->W)`)] THEN
    MP_TAC(ISPECL [`w:W ring`; `ring_pow w ((u:A->W)(ccf(p EXP i))) p`;
                   `ring_pow w ((Y':num->V->W) (p EXP i) e0) p`;
                   `(u:A->W)((dl:num->A) i)`; `(u:A->W)((dl':num->A) i)`;
                   `(u:A->W)((ccf:num->A) nu)`;
                   `(Y':num->V->W) nu e0`]
     (INTEGRAL_DOMAIN_RULE
       `!w Ap Zp D D' C P:W.
          integral_domain w /\ Ap IN ring_carrier w /\ Zp IN ring_carrier w /\
          D IN ring_carrier w /\ D' IN ring_carrier w /\ C IN ring_carrier w /\
          P IN ring_carrier w /\ ~(P = ring_0 w) /\
          ring_mul w Ap Zp = ring_mul w D (ring_mul w C P) /\
          Zp = ring_mul w D' P
          ==> ring_mul w Ap D' = ring_mul w D C`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_of_num r p:A`; `p:num`; `deg:num`;
                 `\i. (ccf:num->A)(p EXP i)`; `dl:num->A`; `dl':num->A`]
    FVECT_PROFILE_UNITS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `1 <= p EXP i`)) (concl th)))
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `p EXP i` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ccf:num->A`)) (concl th) &&
      can (find_term ((=) `Y':num->V->W`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `dl:num->A`)) (concl th) &&
      can (find_term ((=) `dl':num->A`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!i. i < deg ==> (Y':num->V->W) (p EXP i) IN S` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `1 <= p EXP i`)) (concl th)))
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `p EXP i` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ccf:num->A`)) (concl th) &&
      can (find_term ((=) `Y':num->V->W`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ring_unit r ((ccf:num->A)(p EXP i))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(Y:num->V->W) (p EXP i) IN S /\ (Y':num->V->W)
                  (p EXP i) IN S'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `p EXP i` o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `Y:num->V->W`))
            (concl th) &&
          can (find_term ((=) `S:(V->W)->bool`)) (concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num`));
        FIRST_ASSUM(MP_TAC o SPEC `p EXP i` o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `Y':num->V->W`))
            (concl th) &&
          can (find_term ((=) `S':(V->W)->bool`)) (concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num`))] THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `S:(V->W)->bool`;
                   `(Y:num->V->W) (p EXP i)`; `(Y:num->V->W) (p EXP i)`;
                   `ring_inv r ((ccf:num->A)(p EXP i))`]
      HOPF_ORDER_POINTWISE_CLOSED) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(M:V group)` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_ORDER_EXTENSIONAL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`;
                            `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(Y':num->V->W) (p EXP i) x IN ring_carrier w /\
                  (u:A->W)(ring_inv r (ccf(p EXP i))) IN ring_carrier w /\
                  (u:A->W)(ccf(p EXP i)) IN ring_carrier w`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                              `m:(W->W)->V->V`; `S':(V->W)->bool`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_INV];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_INV]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
    SUBGOAL_THEN `ring_mul w ((u:A->W)(ring_inv r (ccf(p EXP i))))
                  (u(ccf(p EXP i))) =
                  ring_1 w` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(r,w) (u:A->W)`)); RING_INV;
        RING_UNIT_IN_CARRIER; RING_MUL_LINV; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r,w) (u:A->W)`)];
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `S':(V->W)->bool`;
                 `Fq:K ring`; `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`;
                 `Y':num->V->W`; `deg:num`] FVECT_HOPF_ORDER_GENERATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `S':(V->W)->bool`;
                 `Fq:K ring`; `s:K->V->V`; `e0:V`; `chi:K->A`; `c:A`;
                 `Y':num->V->W`] FVECT_HOPF_ORDER_DECOMPOSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ]);;

let FVECT_HOPF_ORDER_UNIQUE = prove
 (`!r w (u:A->W) (M:V group) m S S' (Fq:K ring) s e0 chi z.
        DVR r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        field Fq /\ FINITE(ring_carrier Fq) /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M ==> ?c. c IN ring_carrier Fq /\ x = s c e0) /\
        (!g a x. g IN group_carrier(galois_group(r,w) u) /\
                 a IN ring_carrier Fq /\ x IN group_carrier M
                 ==> m g (s a x) = s a (m g x)) /\
        z IN ring_carrier w /\ ring_order w z = ring_char Fq /\
        (!a. a IN ring_carrier Fq ==> chi a IN ring_carrier r) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> chi(ring_mul Fq a b) = ring_mul r (chi a) (chi b)) /\
        chi(ring_1 Fq) = ring_1 r /\ chi(ring_0 Fq) = ring_0 r /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
               ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
               ==> a = b) /\
        (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
               ==> ring_divides r (ring_of_num r (ring_char Fq))
                     (ring_sub r (chi(ring_add Fq a b))
                                 (ring_add r (chi a) (chi b)))) /\
        ring_irreducible r (ring_of_num r (ring_char Fq)) /\
        ~(ring_char Fq = 2) /\
        hopf_order (r,w) u M m S /\ hopf_order (r,w) u M m S' /\ S SUBSET S'
        ==> S = S'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID(r:A ring) /\ integral_domain r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(Fq:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (ring_of_num r (CARD(ring_carrier(Fq:K ring)) - 1):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_UNIT_OF_NUM THEN EXISTS_TAC `ring_char(Fq:K ring)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `deg:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_char(Fq:K ring) divides 1` MP_TAC THENL
     [SUBGOAL_THEN `1 = ring_char(Fq:K ring) EXP deg -
                        (ring_char Fq EXP deg - 1)` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 = n - (n - 1)`) THEN
        REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_0];
        MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
      ASM_SMT_TAC[DIVIDES_ONE; PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `S:(V->W)->bool`; `Fq:K ring`;
                 `s:K->V->V`; `e0:V`; `z:W`] FVECT_HOPF_ORDER_EXTREMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Smin:(V->W)->bool`
    (X_CHOOSE_THEN `Smax:(V->W)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `Smin:(V->W)->bool`; `Smax:(V->W)->bool`;
                 `Fq:K ring`; `s:K->V->V`; `e0:V`; `chi:K->A`;
                 `ring_inv r (ring_of_num r
                              (CARD(ring_carrier(Fq:K ring)) - 1)):A`]
    FVECT_HOPF_ORDER_UNIQUE_STABLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM; RING_MUL_LINV] THEN
    ASM_SMT_TAC[SUBSET_TRANS];
    DISCH_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[SUBSET_TRANS]);;
