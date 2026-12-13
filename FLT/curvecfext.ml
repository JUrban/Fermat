(* ========================================================================= *)
(* Transcendental elements and constant field extensions. The powers of an   *)
(* element x transcendental over a field k are distinct and independent over *)
(* k (TRANSCENDENTAL_OVER_POWERS_INDEPENDENT), and for algebras k1 and l0    *)
(* over a field k0 with x in l0 transcendental over k0, the element 1 (x) x  *)
(* of the tensor product k1 (x) l0 is transcendental over k1                 *)
(* (TENSOR_RING_INR_TRANSCENDENTAL_OVER). Helpers for the constant field     *)
(* extension of a curve.                                                     *)
(* For a ring homomorphism f from k1 (x) l0 into a field l, the images of k1 *)
(* and l0 generate l when l is the fraction field of the image               *)
(* (CFEXT_SUBFIELD_GENERATED); f(1 (x) x) is transcendental over k1 when f   *)
(* kills no nonzero polynomial at 1 (x) x (CFEXT_TRANSCENDENTAL); and l is   *)
(* finite over k1(f(1 (x) x)) when l0 is finite over k0(x)                   *)
(* (CFEXT_FINITE_EXTENSION).                                                 *)
(* A prime P of T = k1 (x) l0 contains no nonzero polynomial over k1 in 1    *)
(* (x) x (CFEXT_PRIME_IDEAL); a curve over a perfect field k, with x         *)
(* transcendental over k and l finite over k(x), has a canonical divisor     *)
(* (CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL); the residue field of T at   *)
(* such a P is a constant field extension (CONSTANT_FIELD_EXTENSION_CORE),   *)
(* over a perfect k1 a curve with a canonical divisor                        *)
(* (CURVE_CONSTANT_FIELD_EXTENSION).                                         *)
(* At a prime P of T as above, the base change hypotheses of                 *)
(* curvebcplaces.ml hold for l0 and the residue field                        *)
(* (CFEXT_BASE_CHANGE_SETUP); over an algebraically closed k the places of l *)
(* extend to an injective place map (CURVE_BASE_CHANGE_PLACE_MAP_INJECTIVE); *)
(* for a curve over an algebraically closed k0 and a perfect k1 the constant *)
(* field extension keeps finite independent sets independent and has an      *)
(* injective place map (CURVE_CONSTANT_FIELD_EXTENSION_PLACE_ALGCLOSED).     *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

needs "Library/fieldtheory.ml";;
needs "Algebra/algebras.ml";;
needs "FLT/tensorfield.ml";;
needs "FLT/curvecurve.ml";;
needs "FLT/curvekahler.ml";;
needs "FLT/curvegenus.ml";;
needs "FLT/curvebcplaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Powers of a transcendental element. The local lets: core, a vanishing     *)
(* combination of powers of x has zero coefficients; inj, the powers of      *)
(* x are distinct.                                                           *)
(* ------------------------------------------------------------------------- *)

let TRANSCENDENTAL_OVER_POWERS_INDEPENDENT =
  let core = prove
   (`!k l (h:A->B) x i c.
          ring_homomorphism(k,l) h /\ transcendental_over (k,l) h x /\
          FINITE i /\ (!n. n IN i ==> c n IN ring_carrier k) /\
          ring_sum l i (\n. ring_mul l (h(c n)) (ring_pow l x n)) = ring_0 l
          ==> !n. n IN i ==> c n = ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
    REWRITE_TAC[algebraic_over] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_sum (poly_ring k (:1)) i
        (\n. ring_mul (poly_ring k (:1)) (poly_const k ((c:num->A) n))
               (ring_pow (poly_ring k (:1)) (poly_var k one) n))`) THEN
    REWRITE_TAC[RING_SUM] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> ~(~p /\ q) ==> r`) THEN CONJ_TAC
        THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_RING_SUM o lhand o snd)
         THEN
      ASM_SIMP_TAC[IN_UNIV; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                   RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW;
                   RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[POLY_EXTEND_CONST_VARPOW];
      DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `coeff n:((1->num)->A)->A`) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o lhand o lhand o
          snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[POLY_RING_CLAUSES; RING_POLYNOMIAL_MUL;
           RING_POLYNOMIAL_POW;
                     RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `!m. m IN i
            ==> coeff n (ring_mul (poly_ring k (:1)) (poly_const k ((c:num->A)
                m))
                          (ring_pow (poly_ring k (:1)) (poly_var k one) m)) =
                if m = n then c n else ring_0 k`
      ASSUME_TAC THENL
       [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW] THEN
        ASM_CASES_TAC `m:num = n` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      BETA_TAC THEN FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SUM_EQ th])
          THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; POLY_RING_CLAUSES; COEFF_POLY_0]]) in
  let inj = prove
   (`!k l (h:A->B) x.
          field k /\ ring_homomorphism(k,l) h /\ transcendental_over (k,l) h x
          ==> !m n. ring_pow l x m = ring_pow l x n <=> m = n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_TAC THEN ASM_CASES_TAC `m:num = n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(n:num = m)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `{m:num,n}`;
                   `\j:num. if j = m then ring_1 k else ring_neg k (ring_1
                       k:A)`]
                  core) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `(h:A->B)(ring_1 k) = ring_1 l /\
                    h(ring_neg k (ring_1 k)) = ring_neg l (ring_1 l)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_homomorphism; RING_1];
          ALL_TAC] THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
          NOT_IN_EMPTY] THEN
      BETA_TAC THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      REWRITE_TAC[RING_1; RING_NEG] THEN ASM_SIMP_TAC[RING_POW; RING_MUL_LID]
          THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL_LNEG; RING_NEG; RING_1] THEN
      SUBGOAL_THEN `ring_mul l (ring_1 l) (ring_pow l x n) = ring_pow l (x:B)
          n`
      SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_LID; RING_POW]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW; RING_NEG; RING_ADD_RZERO; RING_ADD_RNEG];
      DISCH_THEN(MP_TAC o SPEC `m:num`) THEN BETA_TAC THEN
      ASM_SIMP_TAC[IN_INSERT; FIELD_NONTRIVIAL]]) in
 prove
 (`!k l (h:A->B) x.
        field k /\ ring_homomorphism(k,l) h /\ transcendental_over (k,l) h x
        ==> (!m n. ring_pow l x m = ring_pow l x n <=> m = n) /\
            module_independent k (algebra_module (k,l) h)
                               (IMAGE (ring_pow l x) (:num))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m n. ring_pow l (x:B) m = ring_pow l x n <=> m = n`
  ASSUME_TAC THENL [ASM_MESON_TAC[inj]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  REWRITE_TAC[algebra_module; module_independent] THEN BETA_TAC THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; RING_POW]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SUBSET_IMAGE; SUBSET_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num->bool` SUBST_ALL_TAC) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `i:num->bool`;
                 `\n. (c:B->A)(ring_pow l x n)`] core) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ];
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_SUM_IMAGE; o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* Transcendence of 1 (x) x in a tensor product over a field.                *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_INR_TRANSCENDENTAL_OVER = prove
 (`!k0 k1 l0 (g:A->C) (h0:A->B) x.
        field k0 /\ ring_homomorphism(k0,k1) g /\
        ring_homomorphism(k0,l0) h0 /\ transcendental_over (k0,l0) h0 x
        ==> transcendental_over (k1,tensor_ring (k0,k1,l0) (g,h0))
                                (tensor_ring_inl (k0,k1,l0) (g,h0))
                                (tensor_ring_inr (k0,k1,l0) (g,h0) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `l0:B ring`; `h0:A->B`; `x:B`]
      TRANSCENDENTAL_OVER_POWERS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l0` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x IN
                ring_carrier(tensor_ring (k0,k1,l0) (g,h0))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(l0,tensor_ring (k0,k1,l0) (g:A->C,h0:A->B))
                  (tensor_ring_inr (k0,k1,l0) (g,h0))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[transcendental_over; algebraic_over] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_polynomial k1 (p:(1->num)->C)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(1->num)->C) IN ring_carrier(poly_ring k1 (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries k1 (p:(1->num)->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:C ring`; `tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)`;
                 `tensor_ring_inl (k0,k1,l0) (g:A->C,h0:A->B)`;
                 `\v:1. tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x`;
                 `p:(1->num)->C`] POLY_EXTEND_UNIVARIATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  UNDISCH_TAC `~(p:(1->num)->C = ring_0(poly_ring k1 (:1)))` THEN
  REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF; POLY_RING_CLAUSES; COEFF_POLY_0] THEN
  X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `poly_deg k1 (p:(1->num)->C) < j` THENL
   [ASM_SMT_TAC[COEFF_ABOVE_DEG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                 `0..poly_deg k1 (p:(1->num)->C)`;
                 `\j. coeff j (p:(1->num)->C)`; `ring_pow l0 (x:B)`]
                TENSOR_RING_SUM_INDEPENDENT_EQ_0) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; COEFF_IN_CARRIER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INDEPENDENT_MONO THEN
      EXISTS_TAC `IMAGE (ring_pow l0 (x:B)) (:num)` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IMAGE_SUBSET; SUBSET_UNIV];
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      MATCH_MP_TAC(MESON[] `(a:D) = b ==> a = c ==> b = c`) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l0:B ring`; `tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)`;
                     `tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B)`]
                    RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:B`; `i:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC TENSOR_RING_MUL_INL_INR THEN
      ASM_SIMP_TAC[RING_POW; COEFF_IN_CARRIER]];
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Constant field extension. T = k1 (x) l0 is the tensor product of algebras *)
(* over k0 and f : T -> l a ring homomorphism into a field l. The local lets *)
(* of CFEXT_FINITE_EXTENSION: inclsub, f o inr maps k0(x) into E = k1(f(1    *)
(* (x) x)); gensub, l is generated over E by the images of generators of l0  *)
(* over k0(x); algsub, those images are algebraic over E.                    *)
(* ------------------------------------------------------------------------- *)

let CFEXT_SUBFIELD_GENERATED = prove
 (`!k0 k1 l0 (g:A->C) (h0:A->B) (l:D ring) f.
        ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0 /\
        field l /\ ring_homomorphism(tensor_ring (k0,k1,l0) (g,h0),l) f /\
        (!z. z IN ring_carrier l
             ==> ?a b. a IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                       b IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                       ~(f b = ring_0 l) /\ ring_mul l (f b) z = f a)
        ==> subfield_generated l
             (IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier k1)
              UNION
              IMAGE (f o tensor_ring_inr (k0,k1,l0) (g,h0)) (ring_carrier l0))
                  =
            l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)`; `l:D ring`;
                 `f:((C#B->A)->bool)->D`;
                 `IMAGE (tensor_ring_inl (k0,k1,l0) (g:A->C,h0:A->B))
                        (ring_carrier k1) UNION
                  IMAGE (tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B))
                        (ring_carrier l0)`]
    SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TENSOR_RING_SUBRING_GENERATED; IMAGE_UNION; GSYM IMAGE_o] THEN
  DISCH_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`l:D ring`; rand(lhand w)]
    SUBRING_SUBSET_SUBFIELD_GENERATED)) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBFIELD_GENERATED_EQ; GSYM SUBSET_ANTISYM_EQ;
              RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:D`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:(C#B->A)->bool`; `b:(C#B->A)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(f:((C#B->A)->bool)->D) b IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `z = ring_mul l (ring_inv l ((f:((C#B->A)->bool)->D) b)) (f a)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul l ((f:((C#B->A)->bool)->D) b) z = f a` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ASM_SIMP_TAC[]]);;

let CFEXT_TRANSCENDENTAL = prove
 (`!k0 k1 l0 (g:A->C) (h0:A->B) (l:D ring) f x.
        ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0 /\
        ring_homomorphism(tensor_ring (k0,k1,l0) (g,h0),l) f /\
        x IN ring_carrier l0 /\
        (!p. p IN ring_carrier(poly_ring k1 (:1)) /\
             f(poly_extend (k1,tensor_ring (k0,k1,l0) (g,h0))
                (tensor_ring_inl (k0,k1,l0) (g,h0))
                (\v. tensor_ring_inr (k0,k1,l0) (g,h0) x) p) = ring_0 l
             ==> p = ring_0(poly_ring k1 (:1)))
        ==> transcendental_over (k1,l) (f o tensor_ring_inl (k0,k1,l0) (g,h0))
                                (f(tensor_ring_inr (k0,k1,l0) (g,h0) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x IN
    ring_carrier(tensor_ring (k0,k1,l0) (g,h0))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[transcendental_over; algebraic_over] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> p /\ ~(p /\ q)`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `p:(1->num)->C` THEN STRIP_TAC
      THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(1->num)->C`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k1:C ring`; `tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)`;
                 `l:D ring`; `tensor_ring_inl (k0,k1,l0) (g:A->C,h0:A->B)`;
                 `(:1)`; `\v:1. tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x`;
                 `f:((C#B->A)->bool)->D`; `p:(1->num)->C`]
                     POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; DISCH_THEN SUBST1_TAC]
       THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN REWRITE_TAC[o_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let CFEXT_FINITE_EXTENSION =
  let inclsub = prove
   (`!k0 k1 l0 (g:A->C) (h0:A->B) (l:D ring) (f:((C#B->A)->bool)->D) x.
          field l0 /\ ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0
              /\
          field l /\ ring_homomorphism(tensor_ring (k0,k1,l0) (g,h0),l) f /\
          x IN ring_carrier l0
          ==> ring_monomorphism(l0,l) (f o tensor_ring_inr (k0,k1,l0) (g,h0))
              /\
              IMAGE (f o tensor_ring_inr (k0,k1,l0) (g,h0))
               (ring_carrier(subfield_generated l0 (x INSERT IMAGE h0
                   (ring_carrier k0))))
              SUBSET
              ring_carrier(subfield_generated l
               (f(tensor_ring_inr (k0,k1,l0) (g,h0) x) INSERT
                IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier
                    k1)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`]
      RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(l0,l)
       ((f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism(l0,l)
       ((f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l0:B ring`; `l:D ring`;
       `(f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B)`]
       FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l0:B`) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1; FIELD_NONTRIVIAL];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`l0:B ring`; `l:D ring`;
      `(f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B)`;
      `(x:B) INSERT IMAGE (h0:A->B) (ring_carrier k0)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; INSERT_SUBSET; SUBSET;
                   FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[IMAGE_CLAUSES; INSERT_SUBSET; o_THM; IN_INSERT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INSERT; IN_IMAGE; o_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `(g:A->C) c` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; TENSOR_RING_INL_INR]) in
  let gensub = prove
   (`!k0 k1 l0 (g:A->C) (h0:A->B) (l:D ring) (f:((C#B->A)->bool)->D) x bs.
          field l0 /\ ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0
              /\
          field l /\ ring_homomorphism(tensor_ring (k0,k1,l0) (g,h0),l) f /\
          (!z. z IN ring_carrier l
               ==> ?a b. a IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                         b IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                         ~(f b = ring_0 l) /\ ring_mul l (f b) z = f a) /\
          x IN ring_carrier l0 /\ bs SUBSET ring_carrier l0 /\
          ring_carrier(subfield_generated l0
           (ring_carrier(subfield_generated l0 (x INSERT IMAGE h0 (ring_carrier
               k0)))
            UNION bs)) = ring_carrier l0
          ==> subfield_generated l
               (ring_carrier(subfield_generated l
                 (f(tensor_ring_inr (k0,k1,l0) (g,h0) x) INSERT
                  IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier
                      k1)))
                UNION IMAGE (f o tensor_ring_inr (k0,k1,l0) (g,h0)) bs) = l`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                   `l:D ring`; `f:((C#B->A)->bool)->D`; `x:B`] inclsub) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k1,l)
       ((f:((C#B->A)->bool)->D) o tensor_ring_inl (k0,k1,l0) (g:A->C,h0:A->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
      ALL_TAC] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
    MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                   `l:D ring`; `f:((C#B->A)->bool)->D`]
                       CFEXT_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(subfield_generated l
         ((f:((C#B->A)->bool)->D)
          (tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x) INSERT
          IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier k1)))`
              THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
        DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:D` THEN DISCH_TAC THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_UNION] THEN
        ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]];
      MP_TAC(ISPECL [`l0:B ring`; `l:D ring`;
        `(f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0)
            (g:A->C,h0:A->B)`;
        `ring_carrier(subfield_generated l0
           ((x:B) INSERT IMAGE (h0:A->B) (ring_carrier k0))) UNION bs`]
        SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; UNION_SUBSET;
                   RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN REWRITE_TAC[IMAGE_UNION] THEN
      MATCH_MP_TAC(SET_RULE `(s:D->bool) SUBSET e ==> s UNION t SUBSET e UNION
          t`) THEN
      ASM_REWRITE_TAC[]]) in
  let algsub = prove
   (`!k0 k1 l0 (g:A->C) (h0:A->B) (l:D ring) (f:((C#B->A)->bool)->D) x y.
          field l0 /\ ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0
              /\
          field l /\ ring_homomorphism(tensor_ring (k0,k1,l0) (g,h0),l) f /\
          x IN ring_carrier l0 /\
          finite_extension
           (subfield_generated l0 (x INSERT IMAGE h0 (ring_carrier k0)),l0) I
               /\
          y IN ring_carrier l0
          ==> algebraic_over
               (subfield_generated l
                 (f(tensor_ring_inr (k0,k1,l0) (g,h0) x) INSERT
                  IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier
                      k1)),
                l) I (f(tensor_ring_inr (k0,k1,l0) (g,h0) y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                   `l:D ring`; `f:((C#B->A)->bool)->D`; `x:B`] inclsub) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_monomorphism
       (subfield_generated l0 ((x:B) INSERT IMAGE (h0:A->B) (ring_carrier
           k0)),l)
       ((f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B))`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `algebraic_over
       (subfield_generated l0 ((x:B) INSERT IMAGE (h0:A->B) (ring_carrier
           k0)),l)
       ((f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B))
       (((f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B))
        y)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`;
        `(f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0)
            (g:A->C,h0:A->B)`;
        `subfield_generated l0 ((x:B) INSERT IMAGE (h0:A->B) (ring_carrier
            k0))`;
        `l0:B ring`; `l:D ring`; `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                   RING_HOMOMORPHISM_I] THEN
      REWRITE_TAC[I_O_ID] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
      REWRITE_TAC[algebraic_extension] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
      [`(f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B)`;
       `subfield_generated l0 ((x:B) INSERT IMAGE (h0:A->B) (ring_carrier
           k0))`;
       `l:D ring`;
       `((f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B))
        y`]
      ALGEBRAIC_OVER_RANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_carrier(subfield_generated l
       ((f:((C#B->A)->bool)->D)
        (tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x) INSERT
        IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier k1)))` o
     MATCH_MP (REWRITE_RULE[IMP_CONJ] ALGEBRAIC_OVER_SUBRING_GENERATED_MONO))
         THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED; o_THM]) in
 prove
 (`!k0 k1 l0 (g:A->C) (h0:A->B) (l:D ring) f x.
        field k0 /\ field l0 /\
        ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0 /\
        field l /\ ring_homomorphism(tensor_ring (k0,k1,l0) (g,h0),l) f /\
        (!z. z IN ring_carrier l
             ==> ?a b. a IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                       b IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                       ~(f b = ring_0 l) /\ ring_mul l (f b) z = f a) /\
        x IN ring_carrier l0 /\
        finite_extension
         (subfield_generated l0 (x INSERT IMAGE h0 (ring_carrier k0)),l0) I
        ==> finite_extension
             (subfield_generated l
               (f(tensor_ring_inr (k0,k1,l0) (g,h0) x) INSERT
                IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0))
                      (ring_carrier k1)),
              l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`;
     `subfield_generated l0 ((x:B) INSERT IMAGE (h0:A->B) (ring_carrier k0))`;
     `l0:B ring`; `ring_carrier l0:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_OF; SUBFIELD_GENERATED_REFL; SUBSET_REFL;
               IMAGE_I; RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                 `l:D ring`; `f:((C#B->A)->bool)->D`; `x:B`; `bs:B->bool`]
    gensub) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:D->D`;
     `subfield_generated l
       ((f:((C#B->A)->bool)->D)
        (tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x) INSERT
        IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier k1))`;
     `l:D ring`;
     `IMAGE ((f:((C#B->A)->bool)->D) o tensor_ring_inr (k0,k1,l0)
         (g:A->C,h0:A->B))
       bs`]
    FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FINITE_IMAGE;
               FORALL_IN_IMAGE; IMAGE_I] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC algsub THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `subring_generated l
     (ring_carrier(subfield_generated l
       ((f:((C#B->A)->bool)->D)
        (tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x) INSERT
        IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier k1))) UNION
      IMAGE (f o tensor_ring_inr (k0,k1,l0) (g,h0)) bs) = (l:D ring)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASM_REWRITE_TAC[]) THEN
  MP_TAC(ISPECL [`l:D ring`;
    `ring_carrier(subfield_generated l
       ((f:((C#B->A)->bool)->D)
        (tensor_ring_inr (k0,k1,l0) (g:A->C,h0:A->B) x) INSERT
        IMAGE (f o tensor_ring_inl (k0,k1,l0) (g,h0)) (ring_carrier k1))) UNION
      IMAGE (f o tensor_ring_inr (k0,k1,l0) (g,h0)) bs`]
          SUBRING_EQ_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[finite_extension; field_extension]);;

(* ------------------------------------------------------------------------- *)
(* Constant field extension of a curve. The field is the residue field of T  *)
(* = k1 (x) l0 at a prime P that meets no nonzero polynomial over k1 in 1    *)
(* (x) x.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CFEXT_PRIME_IDEAL = prove
 (`!k0 k1 l0 (g:A->C) (h0:A->B) x.
        field k0 /\ field k1 /\
        ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0 /\
        transcendental_over (k0,l0) h0 x
        ==> ?P. prime_ideal (tensor_ring (k0,k1,l0) (g,h0)) P /\
                !p. p IN ring_carrier(poly_ring k1 (:1)) /\
                    poly_extend (k1,tensor_ring (k0,k1,l0) (g,h0))
                     (tensor_ring_inl (k0,k1,l0) (g,h0))
                     (\v. tensor_ring_inr (k0,k1,l0) (g,h0) x) p IN P
                    ==> p = ring_0(poly_ring k1 (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                 `x:B`] TENSOR_RING_INR_TRANSCENDENTAL_OVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[transcendental_over;
                                             algebraic_over]) THEN
  MATCH_MP_TAC PRIME_IDEAL_EXCLUDING_INJECTIVE_IMAGE THEN REWRITE_TAC[ETA_AX]
      THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ASM_MESON_TAC[]]);;

let CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ perfect_field k /\ curve_over (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> curve_has_canonical_divisor (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FINITELY_GENERATED_EXTENSION] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:B->B`;
    `subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `ring_carrier l:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_OF; SUBFIELD_GENERATED_REFL; SUBSET_REFL;
                 IMAGE_I; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    REWRITE_TAC[IMAGE_I] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:B->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `(x:B) INSERT b0` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_carrier(l:B ring)`)) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; INSERT_SUBSET] THEN CONJ_TAC
        THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_UNION; IN_INSERT] THEN
      ASM_MESON_TAC[transcendental_over];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION; IN_INSERT] THEN
      ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_IN_CARRIER;
                    FUN_IN_IMAGE]];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT] THEN ASM_MESON_TAC[SUBSET]]);;

let CONSTANT_FIELD_EXTENSION_CORE = prove
 (`!k0 k1 l0 (g:A->C) (h0:A->B) x.
        field k0 /\ field k1 /\ field l0 /\
        ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0 /\
        transcendental_over (k0,l0) h0 x /\
        finite_extension
         (subfield_generated l0 (x INSERT IMAGE h0 (ring_carrier k0)),l0) I
        ==> ?P. prime_ideal (tensor_ring (k0,k1,l0) (g,h0)) P /\
                transcendental_over
                 (k1,residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                 (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                  tensor_ring_inl (k0,k1,l0) (g,h0))
                 (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P
                   (tensor_ring_inr (k0,k1,l0) (g,h0) x)) /\
                finite_extension
                 (subfield_generated
                   (residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                   (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P
                     (tensor_ring_inr (k0,k1,l0) (g,h0) x) INSERT
                    IMAGE (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                           tensor_ring_inl (k0,k1,l0) (g,h0))
                          (ring_carrier k1)),
                  residue_field (tensor_ring (k0,k1,l0) (g,h0)) P) I /\
                subfield_generated
                 (residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                 (IMAGE (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                         tensor_ring_inl (k0,k1,l0) (g,h0))
                        (ring_carrier k1) UNION
                  IMAGE (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                         tensor_ring_inr (k0,k1,l0) (g,h0))
                        (ring_carrier l0)) =
                residue_field (tensor_ring (k0,k1,l0) (g,h0)) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                 `x:B`] CFEXT_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:((C#B->A)->bool)->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_RESIDUE_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RESIDUE_HOM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l0` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k1 (:1),tensor_ring (k0,k1,l0)
       (g:A->C,h0:A->B))
     (poly_extend (k1,tensor_ring (k0,k1,l0) (g,h0))
       (tensor_ring_inl (k0,k1,l0) (g,h0))
       (\v. tensor_ring_inr (k0,k1,l0) (g,h0) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l0:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(residue_field
                          (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P)
        ==> ?a b. a IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                  b IN ring_carrier(tensor_ring (k0,k1,l0) (g,h0)) /\
                  ~(residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P b =
                    ring_0(residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)) /\
                  ring_mul (residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                   (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P b) z =
                  residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P a`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RESIDUE_FIELD_FRACTION o CONJ
     (ASSUME `prime_ideal (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B))
               (P:((C#B->A)->bool)->bool)`)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:(C#B->A)->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(C#B->A)->bool` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RESIDUE_HOM_EQ_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CFEXT_TRANSCENDENTAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:(1->num)->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> MP_TAC(ISPECL
     [`tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)`;
      `P:((C#B->A)->bool)->bool`; lhand w] RESIDUE_HOM_EQ_0)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CFEXT_FINITE_EXTENSION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CFEXT_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]]);;

let CURVE_CONSTANT_FIELD_EXTENSION = prove
 (`!k0 k1 l0 (g:A->C) (h0:A->B) x.
        field k0 /\ perfect_field k1 /\ field l0 /\
        ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0 /\
        transcendental_over (k0,l0) h0 x /\
        finite_extension
         (subfield_generated l0 (x INSERT IMAGE h0 (ring_carrier k0)),l0) I
        ==> ?P. prime_ideal (tensor_ring (k0,k1,l0) (g,h0)) P /\
                curve_over
                 (k1,residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                 (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                  tensor_ring_inl (k0,k1,l0) (g,h0)) /\
                curve_has_canonical_divisor
                 (k1,residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                 (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                  tensor_ring_inl (k0,k1,l0) (g,h0)) /\
                transcendental_over
                 (k1,residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                 (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                  tensor_ring_inl (k0,k1,l0) (g,h0))
                 (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P
                   (tensor_ring_inr (k0,k1,l0) (g,h0) x)) /\
                finite_extension
                 (subfield_generated
                   (residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                   (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P
                     (tensor_ring_inr (k0,k1,l0) (g,h0) x) INSERT
                    IMAGE (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                           tensor_ring_inl (k0,k1,l0) (g,h0))
                          (ring_carrier k1)),
                  residue_field (tensor_ring (k0,k1,l0) (g,h0)) P) I /\
                subfield_generated
                 (residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
                 (IMAGE (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                         tensor_ring_inl (k0,k1,l0) (g,h0))
                        (ring_carrier k1) UNION
                  IMAGE (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                         tensor_ring_inr (k0,k1,l0) (g,h0))
                        (ring_carrier l0)) =
                residue_field (tensor_ring (k0,k1,l0) (g,h0)) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k0:A ring`; `k1:C ring`; `l0:B ring`; `g:A->C`; `h0:A->B`;
                 `x:B`] CONSTANT_FIELD_EXTENSION_CORE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:((C#B->A)->bool)->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_RESIDUE_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RESIDUE_HOM) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (k1,residue_field (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P)
     (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
      tensor_ring_inl (k0,k1,l0) (g,h0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k1,residue_field (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P)
     (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
      tensor_ring_inl (k0,k1,l0) (g,h0))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MP_TAC(ISPECL
     [`k1:C ring`;
      `residue_field (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P`;
      `residue_hom (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P o
       tensor_ring_inl (k0,k1,l0) (g,h0)`]
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k1:C`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT;
    DISCH_TAC THEN MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL]
        THEN
  EXISTS_TAC `residue_hom (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P
               (tensor_ring_inr (k0,k1,l0) (g,h0) x)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Places of the constant field extension of a curve over an algebraically   *)
(* closed field.                                                             *)
(* ------------------------------------------------------------------------- *)

let CFEXT_BASE_CHANGE_SETUP =
  let fe = prove
   (`!r r' (f:X->Y).
        field r /\ field r' /\ ring_homomorphism(r,r') f
        ==> field_extension (r,r') f`,
    (* Library/fieldtheory.ml *)
    MATCH_ACCEPT_TAC FIELD_HOMOMORPHISM_IMP_EXTENSION) in
  prove
  (`!k0 k1 l0 (g:A->C) (h0:A->B) P.
         field k0 /\ field k1 /\ field l0 /\
         ring_homomorphism(k0,k1) g /\ ring_homomorphism(k0,l0) h0 /\
         prime_ideal (tensor_ring (k0,k1,l0) (g,h0)) P
         ==> field_extension (k0,l0) h0 /\
             field_extension
              (k1,residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
              (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
               tensor_ring_inl (k0,k1,l0) (g,h0)) /\
             field_extension (k0,k1) g /\
             field_extension
              (l0,residue_field (tensor_ring (k0,k1,l0) (g,h0)) P)
              (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
               tensor_ring_inr (k0,k1,l0) (g,h0)) /\
             (!c. c IN ring_carrier k0
                  ==> (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                       tensor_ring_inr (k0,k1,l0) (g,h0)) (h0 c) =
                      (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
                       tensor_ring_inl (k0,k1,l0) (g,h0)) (g c))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_RESIDUE_FIELD) THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RESIDUE_HOM) THEN
   SUBGOAL_THEN
    `ring_homomorphism
      (k1,residue_field (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P)
      (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
       tensor_ring_inl (k0,k1,l0) (g,h0)) /\
     ring_homomorphism
      (l0,residue_field (tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)) P)
      (residue_hom (tensor_ring (k0,k1,l0) (g,h0)) P o
       tensor_ring_inr (k0,k1,l0) (g,h0))`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
     EXISTS_TAC `tensor_ring (k0,k1,l0) (g:A->C,h0:A->B)` THEN
     ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                  RING_HOMOMORPHISM_TENSOR_RING_INR];
     ALL_TAC] THEN
   REPEAT CONJ_TAC THEN
   TRY(MATCH_MP_TAC fe THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC TENSOR_RING_INL_INR THEN
   ASM_REWRITE_TAC[]);;
