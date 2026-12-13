(* ========================================================================= *)
(* Tate's local Fourier transform: the modulus |a| of a nonzero a in a       *)
(* topological field F (the Haar modulus of x |-> a * x on the additive      *)
(* group), the Fourier transform of f against a character psi for a Haar     *)
(* measure m, and its behaviour under x |-> a * x.                           *)
(* The hypothesis second_countable top is added (haar_modulus needs it); the *)
(* local fields that the proof uses are second countable.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

needs "FLT/haarmeasure.ml";;
needs "FLT/adeles_topology.ml";;

(* The modulus: 0 at 0, else the Haar modulus of x |-> a * x.                *)

let tate_modulus = new_definition
 `!(F:A ring) (top:A topology) (a:A).
     tate_modulus F top a =
     if a = ring_0 F then &0
     else haar_modulus (ring_additive_group F) top (\x. ring_mul F a x)`;;

(* The Fourier transform: y |-> integral of f(x) * psi(x * y) dm(x).         *)

let tate_fourier = new_definition
 `!(F:A ring) (psi:A->complex) (m:A measure_space) (f:A->complex) (y:A).
     tate_fourier F psi m f y =
     measure_integral m (\x. f x * psi(ring_mul F x y))`;;

(* C2: the Fourier transform of the indicator of the ball                    *)
(* {x | nv(x - a) <= q zpow --mm} (q = inv(nv p0)) at y is psi(a * y) times  *)
(* the measure of the ball times the indicator of nv y <= q zpow (n + mm),   *)
(* n the level of psi.                                                       *)
(* Generic (k,nv,p0) form as in additive_character_level: nv a discrete      *)
(* nonarchimedean absolute value with nv p0 a generator, closed nv-balls     *)
(* compact, m a Haar measure on the additive group.                          *)

let TATE_FOURIER_INDICATOR_BALL =
  (* local helpers: Haar translation, balls and a zero integral *)
  let TF2_TR = prove
   (`!(k:A ring) (top:A topology) (m:A measure_space) (h:A->complex) b.
       haar_measure (ring_additive_group k) top m /\ b IN ring_carrier k
       ==> measure_integral m (\x. h(ring_add k b x)) = measure_integral m h`,
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL [`ring_add k (b:A)`; `ring_carrier k:A->bool`;
      `m:A measure_space`; `h:A->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ASM_SIMP_TAC[RING_ADD; o_DEF; ETA_AX]) in
  let TF2_IND = prove
   (`!(k:A ring) (top:A topology) (m:A measure_space) (s:A->bool).
       haar_measure (ring_additive_group k) top m /\ compact_in top s
       ==> s IN measure_finite m /\
           measure_integrable m (\x. if x IN s then Cx(&1) else Cx(&0)) /\
           measure_integral m (\x. if x IN s then Cx(&1) else Cx(&0)) =
           Cx(measure_value m s)`,
    REWRITE_TAC[haar_measure; radon_measure] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `Cx(&1)`]
      MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID]) in
  let TF2_ZERO = prove
   (`!(k:A ring) (top:A topology) (m:A measure_space) (g:A->complex) c b.
       haar_measure (ring_additive_group k) top m /\ b IN ring_carrier k /\
       ~(c = Cx(&1)) /\
       (!x. x IN ring_carrier k ==> g(ring_add k b x) = c * g x)
       ==> measure_integral m g = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = ring_carrier k`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) (top:A topology)
                     (m:A measure_space)` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integral m (\x. c * (g:A->complex) x) = measure_integral m g`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `measure_integral m (\x. (g:A->complex)(ring_add k b x))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`m:A measure_space`;
          `\x:A. (g:A->complex)(ring_add k b x)`; `\x:A. c * (g:A->complex) x`]
          MEASURE_INTEGRAL_EQ_ON) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC TF2_TR THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `measure_integrable m (g:A->complex)` THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`; `c:complex`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`~(c = Cx(&1))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]]) in
  let TF2_BIG = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (y:A) (t:int).
       field k /\ nonarchimedean_absolute_value k nv /\
       &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       y IN ring_carrier k /\ ~(nv y <= inv(nv p0) zpow t)
       ==> inv(nv p0) zpow (t + &1) <= nv y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 < inv(nv(p0:A))` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_INV_1] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `y:A = ring_0 k` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `(nv:A->real)(ring_0 k) = &0` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[nonarchimedean_absolute_value; absolute_value; RING_0];
        ALL_TAC] THEN
      UNDISCH_TAC `~(&0 <= inv(nv(p0:A)) zpow t)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_ZPOW_LT THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` ASSUME_TAC) THEN
    SUBGOAL_THEN `nv(y:A) = inv(nv(p0:A)) zpow (--j)` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[REAL_ZPOW_INV; REAL_ZPOW_NEG; REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_CASES_TAC `--j <= t:int` THENL
     [ASM_MESON_TAC[REAL_ZPOW_MONO; REAL_LT_IMP_LE];
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC]) in
  let TF2_ULT = prove
   (`!(k:A ring) (nv:A->real) x0 w r.
       nonarchimedean_absolute_value k nv /\ x0 IN ring_carrier k /\
       w IN ring_carrier k /\ nv x0 <= r
       ==> (nv(ring_add k x0 w) <= r <=> nv w <= r)`,
    REWRITE_TAC[nonarchimedean_absolute_value] THEN REPEAT STRIP_TAC THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `w = ring_add k (ring_neg k x0) (ring_add k x0 (w:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_LZERO];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `max ((nv:A->real)(ring_neg k x0)) (nv(ring_add k x0 (w:A)))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_ADD];
        ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; REAL_MAX_LE]];
      TRANS_TAC REAL_LE_TRANS `max ((nv:A->real)(x0:A)) (nv(w:A))` THEN
      ASM_SIMP_TAC[REAL_MAX_LE]]) in
  let TF2_X0 = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (n:int) (mm:int) (y:A) (z:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       z IN ring_carrier k /\ nv z <= inv(nv p0) zpow (n + &1) /\
       y IN ring_carrier k /\ ~(nv y <= inv(nv p0) zpow (n + mm))
       ==> ring_mul k z (ring_inv k y) IN ring_carrier k /\
           ring_mul k (ring_mul k z (ring_inv k y)) y = z /\
           nv(ring_mul k z (ring_inv k y)) <= inv(nv p0) zpow (--mm)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(nv(p0:A))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(nv(y:A) <= inv(nv(p0:A)) zpow (n + mm))` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_ZPOW_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `y:A`; `n + mm:int`]
      TF2_BIG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul k (ring_mul k z (ring_inv k y)) y = (z:A)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    SUBGOAL_THEN `&0 < (nv:A->real) y` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `inv(nv(p0:A)) zpow ((n + mm) + &1)` THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_RMUL_EQ th)]) THEN
    SUBGOAL_THEN `(nv:A->real)(ring_mul k z (ring_inv k y)) * nv y = nv z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(nv:A->real)(ring_mul k (ring_mul k z (ring_inv k y)) y)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `inv(nv(p0:A)) zpow (n + &1)` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `inv(nv(p0:A)) zpow (--mm) * inv(nv p0) zpow ((n + mm) + &1)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_LT_IMP_NZ] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN INT_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_LT_IMP_LE]]) in
  prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
       (psi:A->complex) (n:int) (a:A) (mm:int) (y:A).
        field k /\ nonarchimedean_absolute_value k nv /\
        p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?j:int. nv x = nv p0 zpow j) /\
        haar_measure (ring_additive_group k) top m /\
        (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
        (!x z. x IN ring_carrier k /\ z IN ring_carrier k
               ==> psi(ring_add k x z) = psi x * psi z) /\
        (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
             ==> psi x = Cx(&1)) /\
        (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
             ~(psi x = Cx(&1))) /\
        a IN ring_carrier k /\ y IN ring_carrier k
        ==> tate_fourier k psi m
              (\x. if x IN ring_carrier k /\
                      nv(ring_sub k x a) <= inv(nv p0) zpow (--mm)
                   then Cx(&1) else Cx(&0)) y =
            psi(ring_mul k a y) *
            Cx(measure_value m {x | x IN ring_carrier k /\
                                    nv x <= inv(nv p0) zpow (--mm)}) *
            (if nv y <= inv(nv p0) zpow (n + mm) then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> &0 <= (nv:A->real) x`
    ASSUME_TAC THENL
     [UNDISCH_TAC `absolute_value k (nv:A->real)` THEN
      SIMP_TAC[absolute_value];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = ring_carrier k`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) (top:A topology)
                     (m:A measure_space)` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(nv(p0:A))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    REWRITE_TAC[tate_fourier] THEN
    ASM_CASES_TAC `nv(y:A) <= inv(nv(p0:A)) zpow (n + mm)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO] THENL
     [SUBGOAL_THEN `!h. measure_integral m h =
                        measure_integral m (\x. (h:A->complex)(ring_add k a x))`
      (fun th -> ONCE_REWRITE_TAC[th]) THENL
       [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC TF2_TR THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `top:A topology`; `m:A measure_space`;
        `{x:A | x IN ring_carrier k /\ nv x <= inv(nv(p0:A)) zpow (--mm)}`]
        TF2_IND) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. if x IN {x:A | x IN ring_carrier k /\
                              nv x <= inv(nv(p0:A)) zpow (--mm)}
               then Cx(&1) else Cx(&0)`;
        `(psi:A->complex)(ring_mul k a y)`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!m (f:A->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                             ==> measure_integral m f =
                                 measure_integral m g`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_ADD;
                   RING_RULE `ring_sub (r:A ring) (ring_add r x y) x = y`;
                   RING_ADD_RDISTRIB; RING_MUL] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_LID;
                  COMPLEX_MUL_RID] THEN
      SUBGOAL_THEN `(psi:A->complex)(ring_mul k u y) = Cx(&1)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
      TRANS_TAC REAL_LE_TRANS
       `inv(nv(p0:A)) zpow (--mm) * inv(nv p0) zpow (n + mm)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_LT_IMP_NZ] THEN
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN INT_ARITH_TAC];
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `n:int`; `mm:int`;
        `y:A`; `x:A`] TF2_X0) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC TF2_ZERO THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `top:A topology`; `(psi:A->complex) x`;
        `ring_mul k x (ring_inv k (y:A))`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_ADD_RDISTRIB; TF2_ULT;
        RING_RULE `ring_sub (r:A ring) (ring_add r x y) z =
                   ring_add r x (ring_sub r y z)`] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_LID]]);;

(* schwartz_bruhat, the NON-ARCHIMEDEAN LOCAL form: locally constant         *)
(* (every preimage open) with compact closure of the support; an adelic      *)
(* Schwartz-Bruhat notion gets its own name later.                           *)

let schwartz_bruhat = new_definition
 `schwartz_bruhat (top:A topology) (f:A->complex) <=>
    (!s. open_in top {x | x IN topspace top /\ f x IN s}) /\
    compact_in top
     (top closure_of {x | x IN topspace top /\ ~(f x = Cx(&0))})`;;

(* C4: Fourier inversion for a Schwartz-Bruhat function, in the generic      *)
(* (k,nv,p0) form of C3.                                                     *)

let TATE_FOURIER_FOURIER_SCHWARTZ_BRUHAT =
  (* local helpers: carrier, bounds, uniform local constancy, balls, finite
    sums *)
  let TF3_CAR = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (m:A measure_space).
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m
       ==> topspace top = ring_carrier k /\ measure_carrier m = ring_carrier k`,
    REWRITE_TAC[nonarchimedean_absolute_value] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[haar_measure; radon_measure]) THEN
    ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD] THEN MESON_TAC[]);
      in
  let TF3_BND = prove
   (`!(k:A ring) (nv:A->real) (f:A->complex).
       field k /\ nonarchimedean_absolute_value k nv /\
       schwartz_bruhat (mtopology(absolute_value_metric k nv)) f
       ==> ?r. &0 < r /\
               !x. x IN ring_carrier k /\ ~(f x = Cx(&0)) ==> nv x <= r`,
    REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_IMP_MBOUNDED) THEN
    ASM_REWRITE_TAC[mbounded; SUBSET; IN_MCBALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_TAC `b:real`)) THEN
    EXISTS_TAC `abs((nv:A->real) c) + abs b + &1` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC(MESON[CLOSURE_OF_SUBSET; SUBSET]
       `!top s x:A. s SUBSET topspace top /\ x IN s ==> x IN top closure_of
         s`) THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_MTOPOLOGY] THEN SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    DISCH_THEN(MP_TAC o SPECL [`c:A`; `ring_neg k (ring_sub k c (x:A))`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_SUB; ABSOLUTE_VALUE_NEG;
      RING_RULE `ring_add (r:A ring) c (ring_neg r (ring_sub r c x)) = x`] THEN
    ASM_REAL_ARITH_TAC); in
  let TF3_LOC = prove
   (`!(k:A ring) (nv:A->real) (f:A->complex) x.
       field k /\ nonarchimedean_absolute_value k nv /\
       (!s. open_in (mtopology(absolute_value_metric k nv))
             {x | x IN topspace(mtopology(absolute_value_metric k nv)) /\
                  f x IN s}) /\
       x IN ring_carrier k
       ==> ?r. &0 < r /\
               !z. z IN ring_carrier k /\ nv(ring_sub k x z) < r ==> f z = f x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{(f:A->complex) x}`) THEN
    ASM_REWRITE_TAC[OPEN_IN_MTOPOLOGY; TOPSPACE_MTOPOLOGY; SUBSET; IN_ELIM_THM;
                    IN_SING; IN_MBALL] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]); in
  let TF3_MINPOS = prove
   (`!(r:A->real) s.
       FINITE s
       ==> (!x. x IN s ==> &0 < r x)
           ==> ?e. &0 < e /\ !x. x IN s ==> e <= r x`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; IN_INSERT] THEN CONJ_TAC THENL
     [MESON_TAC[REAL_LT_01]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min e ((r:A->real) a)` THEN
    REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE] THEN ASM_MESON_TAC[REAL_LE_REFL]); in
  let TF3_BALL2 = prove
   (`!(k:A ring) (nv:A->real) a x t r.
       nonarchimedean_absolute_value k nv /\
       a IN ring_carrier k /\ x IN ring_carrier k /\ t IN ring_carrier k /\
       nv t < r
       ==> (nv(ring_sub k a (ring_add k t x)) < r <=> nv(ring_sub k a x) < r)`,
    REWRITE_TAC[nonarchimedean_absolute_value] THEN REPEAT STRIP_TAC THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `ring_sub k a (x:A) =
                    ring_add k (ring_sub k a (ring_add k t x)) t`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) (ring_sub r a (ring_add r
         t x))
                                  t = ring_sub r a x`];
        ALL_TAC] THEN
      TRANS_TAC REAL_LET_TRANS
       `max ((nv:A->real)(ring_sub k a (ring_add k t x))) (nv t)` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_ADD];
        ASM_REWRITE_TAC[REAL_MAX_LT]];
      SUBGOAL_THEN `ring_sub k a (ring_add k t x) =
                    ring_add k (ring_sub k a x) (ring_neg k (t:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) (ring_sub r a x)
                                  (ring_neg r t) = ring_sub r a (ring_add r t
                                    x)`];
        ALL_TAC] THEN
      TRANS_TAC REAL_LET_TRANS
       `max ((nv:A->real)(ring_sub k a x)) (nv(ring_neg k t))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_NEG];
        ASM_SIMP_TAC[REAL_MAX_LT; ABSOLUTE_VALUE_NEG]]]); in
  let TF3_COVER = prove
   (`!(top:A topology) K (g:A->A->bool).
       compact_in top K /\ (!x. x IN K ==> open_in top (g x) /\ x IN g x)
       ==> ?K'. FINITE K' /\ K' SUBSET K /\
                !x. x IN K ==> ?a. a IN K' /\ x IN g a`,
    (* Multivariate/metric.ml *)
    ACCEPT_TAC COMPACT_IN_IMP_FINITE_POINTED_SUBCOVER); in
  let TF3_UNIF = prove
   (`!(k:A ring) (nv:A->real) (f:A->complex) K.
       field k /\ nonarchimedean_absolute_value k nv /\
       (!s. open_in (mtopology(absolute_value_metric k nv))
             {x | x IN topspace(mtopology(absolute_value_metric k nv)) /\
                  f x IN s}) /\
       compact_in (mtopology(absolute_value_metric k nv)) K /\
       (!x. x IN ring_carrier k /\ ~(f x = Cx(&0)) ==> x IN K)
       ==> ?e. &0 < e /\
               !x t. x IN ring_carrier k /\ t IN ring_carrier k /\ nv t < e
                     ==> f(ring_add k t x) = f x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(K:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[TOPSPACE_MTOPOLOGY]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> ?r. &0 < r /\
                    !z. z IN ring_carrier k /\ (nv:A->real)(ring_sub k x z) < r
                        ==> (f:A->complex) z = f x`
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC TF3_LOC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `rr:A->real`)] THEN
    MP_TAC(ISPECL [`mtopology(absolute_value_metric k (nv:A->real))`;
                   `K:A->bool`;
                   `\x:A. mball (absolute_value_metric k nv) (x,rr x)`]
      TF3_COVER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[OPEN_IN_MBALL] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CENTRE_IN_MBALL THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_MBALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `K':A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`rr:A->real`; `K':A->bool`] TF3_MINPOS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x:A) IN K \/ ring_add k t x IN K` THENL
     [ALL_TAC; ASM_SMT_TAC[RING_ADD]] THEN
    SUBGOAL_THEN `?a:A. a IN K' /\ a IN ring_carrier k /\
                        (nv:A->real)(ring_sub k a x) < rr a /\ nv t < rr a`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [ASM_SMT_TAC[REAL_LTE_TRANS];
        ASM_SMT_TAC[TF3_BALL2; REAL_LTE_TRANS; RING_ADD]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(nv:A->real)(ring_sub k a (ring_add k t x)) < rr a`
    ASSUME_TAC THENL [ASM_SMT_TAC[TF3_BALL2]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_ADD]); in
  let a268_mod = prove
   (`!(k:A ring) (psi:A->complex) (m:A measure_space) (g:A->complex) (c:A)
     (y:A).
       measure_carrier m = ring_carrier k /\ c IN ring_carrier k /\
       y IN ring_carrier k /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z)
       ==> tate_fourier k psi m (\x. psi(ring_mul k c x) * g x) y =
           tate_fourier k psi m g (ring_add k c y)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[tate_fourier] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                           ==> measure_integral m f = measure_integral m g`)
                             THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_RULE `ring_mul (r:A ring) x (ring_add r c y) =
                            ring_add r (ring_mul r c x) (ring_mul r x y)`;
                 RING_MUL] THEN
    CONV_TAC COMPLEX_RING); in
  let a268_cmul = prove
   (`!m (f:A->complex) a.
          measure_integral m (\x. a * f x) = a * measure_integral m f`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
     [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
    ASM_CASES_TAC `a = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~measure_integrable m (\x:A. a * f x)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (a:complex) * (f:A->complex)
        x`;
                   `inv a:complex`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                   ETA_AX];
      ASM_REWRITE_TAC[measure_integral] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]); in
  let a268_ind0 = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (j:int) (z:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\
       z IN ring_carrier k
       ==> tate_fourier k psi m
             (\x. if nv x <= inv(nv p0) zpow j then Cx(&1) else Cx(&0)) z =
           Cx(measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow j}) *
           (if nv z <= inv(nv p0) zpow (n - j) then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = ring_carrier k`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) (top:A topology)
                     (m:A measure_space)` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `(psi:A->complex)(ring_0 k) = Cx(&1)` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_ZPOW_LT THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
                   `m:A measure_space`; `psi:A->complex`; `n:int`;
                   `ring_0 k:A`; `--j:int`; `z:A`]
                     TATE_FOURIER_INDICATOR_BALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INT_NEG_NEG] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; COMPLEX_MUL_LID;
                 INT_ARITH `n + --j:int = n - j`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[tate_fourier] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                           ==> measure_integral m f = measure_integral m g`)
                             THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]); in
  let a268_ffb = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (a:A) (mm:int) (y:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\
       a IN ring_carrier k /\ y IN ring_carrier k
       ==> tate_fourier k psi m (tate_fourier k psi m
             (\x. if x IN ring_carrier k /\
                     nv(ring_sub k x a) <= inv(nv p0) zpow (--mm)
                  then Cx(&1) else Cx(&0))) y =
           Cx(measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow (--mm)}) *
           Cx(measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow (n + mm)}) *
           (if nv(ring_add k a y) <= inv(nv p0) zpow (--mm)
            then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = ring_carrier k`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) (top:A topology)
                     (m:A measure_space)` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> tate_fourier k psi m
               (\x. if x IN ring_carrier k /\
                       nv(ring_sub k x a) <= inv(nv p0) zpow (--mm)
                    then Cx(&1) else Cx(&0)) x =
              psi(ring_mul k a x) *
              Cx(measure_value m {x | x IN ring_carrier k /\
                                      nv x <= inv(nv p0) zpow (--mm)}) *
              (if nv x <= inv(nv(p0:A)) zpow (n + mm)
               then Cx(&1) else Cx(&0))`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
                     `m:A measure_space`; `psi:A->complex`; `n:int`;
                     `a:A`; `mm:int`; `w:A`] TATE_FOURIER_INDICATOR_BALL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
                      DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `tate_fourier k psi m
       (\x. psi(ring_mul k a x) *
            Cx(measure_value m {x | x IN ring_carrier k /\
                                    nv x <= inv(nv p0) zpow (--mm)}) *
            (if nv x <= inv(nv(p0:A)) zpow (n + mm)
             then Cx(&1) else Cx(&0))) y` THEN
    CONJ_TAC THENL
     [CONV_TAC(BINOP_CONV(REWR_CONV tate_fourier)) THEN
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!m (f:A->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                             ==> measure_integral m f = measure_integral m g`)
                               THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `psi:A->complex`; `m:A measure_space`;
       `\x. Cx(measure_value m {x | x IN ring_carrier k /\
                                    nv x <= inv(nv p0) zpow (--mm)}) *
            (if nv x <= inv(nv(p0:A)) zpow (n + mm)
             then Cx(&1) else Cx(&0))`; `a:A`; `y:A`] a268_mod) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN
    REWRITE_TAC[tate_fourier; GSYM COMPLEX_MUL_ASSOC; a268_cmul] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
                   `m:A measure_space`; `psi:A->complex`; `n:int`;
                   `n + mm:int`; `ring_add k a y:A`] a268_ind0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tate_fourier; INT_ARITH `n - (n + mm):int = --mm`] THEN
    DISCH_THEN ACCEPT_TAC); in
  let a268_zlt = prove
   (`!x a b. &1 < x
             ==> (x zpow a < x zpow b <=> a < b) /\
                 (x zpow a <= x zpow b <=> a <= b)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!a b. a < b ==> x zpow a < x zpow b` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_MONO_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a b. a <= b ==> x zpow a <= x zpow b` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_MONO THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_MESON_TAC[REAL_NOT_LT; INT_NOT_LT; REAL_NOT_LE; INT_NOT_LE]); in
  let a268_disc = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (z:A) (mm:int).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       z IN ring_carrier k
       ==> (nv z < inv(nv p0) zpow mm <=> nv z <= inv(nv p0) zpow (mm - &1))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 < inv(nv(p0:A))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `z:A = ring_0 k` THENL
     [ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
      SUBGOAL_THEN `&0 < inv(nv(p0:A))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST1_TAC) THEN
    SUBGOAL_THEN `nv(p0:A) zpow j = inv(nv p0) zpow (--j)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ZPOW_INV; REAL_ZPOW_NEG; REAL_INV_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[a268_zlt] THEN INT_ARITH_TAC); in
  let a268_reps = prove
   (`!(k:A ring) (nv:A->real) (K:A->bool) r.
       nonarchimedean_absolute_value k nv /\ FINITE K /\
       K SUBSET ring_carrier k /\ &0 < r
       ==> ?S. FINITE S /\ S SUBSET K /\
               (!c d. c IN S /\ d IN S /\ ~(c = d)
                      ==> r <= nv(ring_sub k c d)) /\
               (!a. a IN K ==> ?c. c IN S /\ nv(ring_sub k a c) < r)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
     [ASM_MESON_TAC[nonarchimedean_absolute_value]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y z. x IN ring_carrier k /\ y IN ring_carrier k /\
              z IN ring_carrier k /\
              (nv:A->real)(ring_sub k x y) < r /\ nv(ring_sub k y z) < r
              ==> nv(ring_sub k x z) < r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_sub (k:A ring) x z = ring_add k (ring_sub k x y) (ring_sub k y z)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_add (r:A ring) (ring_sub r x y) (ring_sub r y z) =
          ring_sub r x z`];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC
       `max ((nv:A->real)(ring_sub k x y))
            (nv(ring_sub (k:A ring) y z))` THEN
      ASM_REWRITE_TAC[REAL_MAX_LT] THEN
      ASM_MESON_TAC[nonarchimedean_absolute_value; RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier k /\ y IN ring_carrier k
            ==> ((nv:A->real)(ring_sub k x y) < r <=> nv(ring_sub k y x) < r)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_SUB]; ALL_TAC] THEN
    ABBREV_TAC `s = \a:A. @c. c IN K /\ (nv:A->real)(ring_sub k a c) < r` THEN
    SUBGOAL_THEN `!a:A. a IN K ==> s a IN K /\ (nv:A->real)(ring_sub k a (s
      a)) < r`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXPAND_TAC "s" THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `a:A` THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; ABSOLUTE_VALUE_0];
      ALL_TAC] THEN
    EXISTS_TAC `IMAGE (s:A->A) K` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[IN_IMAGE]] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LE] THEN
    DISCH_TAC THEN EXPAND_TAC "s" THEN AP_TERM_TAC THEN ABS_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
                  s a IN ring_carrier k /\ s b IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(nv:A->real)(ring_sub k a (b:A)) < r` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[SUBSET]); in
  let a269_cind = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (m:A measure_space) (c:A)
     (e:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       c IN ring_carrier k
       ==> compact_in top {x | x IN ring_carrier k /\ nv(ring_sub k x c) <= e}
         /\
           measure_integrable m (\x. if x IN ring_carrier k /\ nv(ring_sub k x
             c) <= e
                                     then Cx(&1) else Cx(&0)) /\
           measure_integral m (\x. if x IN ring_carrier k /\ nv(ring_sub k x
             c) <= e
                                   then Cx(&1) else Cx(&0)) =
           Cx(measure_value m {x | x IN ring_carrier k /\ nv(ring_sub k x c)
             <= e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN
     `compact_in top {x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c)
       <= e}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
      EXISTS_TAC `{x | x IN ring_carrier k /\ (nv:A->real) x <= max (nv c) e}`
        THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC
         THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (c:A)`; `c:A`] o CONJUNCT2 o
          GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
        ASM_SIMP_TAC[RING_SUB; RING_RULE `ring_add (k:A ring) (ring_sub k x c)
          c = x`] THEN
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
         `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e} =
          mcball (absolute_value_metric k nv) (c,e)`
        SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[CLOSED_IN_MCBALL]] THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; mcball; EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ABSOLUTE_VALUE_SUB]];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e} IN
       measure_finite m`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) (top:A topology) (m:A
       measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e}`;
        `Cx(&1)`]
      MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID]); in
  let a269_dec = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (g:A->complex) (r:real) (R:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       (!s. compact_in top {x | x IN ring_carrier k /\ nv x <= s}) /\ &0 < r /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k /\ nv(ring_sub k x z)
         < r
              ==> g x = g z) /\
       (!x. x IN ring_carrier k /\ ~(g x = Cx(&0)) ==> nv x <= R)
       ==> ?S. FINITE S /\ S SUBSET ring_carrier k /\
               !x. x IN ring_carrier k
                   ==> g x = vsum S (\c. g c *
                         (if x IN ring_carrier k /\ nv(ring_sub k x c) < r
                          then Cx(&1) else Cx(&0)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN
     `!x a c. x IN ring_carrier k /\ a IN ring_carrier k /\ c IN ring_carrier
       k /\
              (nv:A->real)(ring_sub k x a) < r /\ nv(ring_sub k a c) < r
              ==> nv(ring_sub k x c) < r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (a:A)`; `ring_sub k a (c:A)`] o
        CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
      ASM_SIMP_TAC[RING_SUB; RING_RULE
       `ring_add (k:A ring) (ring_sub k x a) (ring_sub k a c) = ring_sub k x
         c`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `{x | x IN ring_carrier k /\ (nv:A->real)
      x <= R}`;
      `\x:A. mball (absolute_value_metric k nv) (x,r)`] TF3_COVER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[OPEN_IN_MBALL; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
      STRIP_TAC THEN MATCH_MP_TAC CENTRE_IN_MBALL THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `K:A->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_MBALL] THEN SIMP_TAC[] THEN
    DISCH_THEN(LABEL_TAC "cov") THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `K:A->bool`; `r:real`] a268_reps)
      THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `S:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sep")
        (LABEL_TAC "rep"))))) THEN
    EXISTS_TAC `S:A->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(S:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(g:A->complex) x = Cx(&0)` THENL
     [ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      SUBGOAL_THEN `(g:A->complex) c = g x` (fun th -> ASM_REWRITE_TAC[th;
        COMPLEX_MUL_LZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[ABSOLUTE_VALUE_SUB; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(nv:A->real) x <= R` ASSUME_TAC THENL [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?c0:A. c0 IN S /\ (nv:A->real)(ring_sub k x c0) < r`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "cov" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)]
         THEN
      REMOVE_THEN "rep" (MP_TAC o SPEC `a:A`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `a:A` THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (c:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `x:A`; `a:A`]
        ABSOLUTE_VALUE_SUB) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `vsum S (\c:A. if c = c0 then (g:A->complex) x else vec
      0)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[VSUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `c:A = c0` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
      SUBGOAL_THEN `r <= (nv:A->real)(ring_sub k c c0)` MP_TAC THENL
       [USE_THEN "sep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)
        THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:A` THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (c0:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `c:A`; `x:A`]
        ABSOLUTE_VALUE_SUB) THEN
      ASM_SIMP_TAC[]]); in
  let a270_lcint = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (g:A->complex) (e:real) (R:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!s. compact_in top {x | x IN ring_carrier k /\ nv x <= s}) /\ &0 < e /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k /\ nv(ring_sub k x z)
         < e
              ==> g x = g z) /\
       (!x. x IN ring_carrier k /\ ~(g x = Cx(&0)) ==> nv x <= R)
       ==> measure_integrable m g`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`nv(p0:A):real`; `e:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`; `g:A->complex`;
      `inv(nv(p0:A)) zpow (--(&N))`; `R:real`] a269_dec) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV; REAL_INV_INV] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_POW_LT];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `S:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec"))))] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. vsum S (\c:A. (g:A->complex) c *
         (if x IN ring_carrier k /\
             nv(ring_sub k x c) <= inv(nv(p0:A)) zpow (--(&N) - &1)
          then Cx(&1) else Cx(&0)))`; `g:A->complex`] MEASURE_INTEGRAL_AE_EQ)
            THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `\c:A x:A. (g:A->complex) c *
           (if x IN ring_carrier k /\
               nv(ring_sub k x c) <= inv(nv(p0:A)) zpow (--(&N) - &1)
            then Cx(&1) else Cx(&0))`; `S:A->bool`] MEASURE_INTEGRAL_VSUM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(c:A) IN S`; `(S:A->bool) SUBSET ring_carrier
         k`] THEN
        SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`; `m:A
        measure_space`;
        `c:A`; `inv(nv(p0:A)) zpow (--(&N) - &1)`] a269_cind) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. if x IN ring_carrier k /\
                  nv(ring_sub k x c) <= inv(nv(p0:A)) zpow (--(&N) - &1)
               then Cx(&1) else Cx(&0)`; `(g:A->complex) c`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`; `m:A
        measure_space`]
        TF3_CAR) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REMOVE_THEN "dec" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(c:A) IN S`; `(S:A->bool) SUBSET ring_carrier
         k`] THEN
        SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `ring_sub k x (c:A)`;
        `--(&N):int`] a268_disc) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[]]); in
  let a270_psilc = prove
   (`!(k:A ring) (nv:A->real) (psi:A->complex) (Q:real) (w:A).
       field k /\ nonarchimedean_absolute_value k nv /\ &0 < Q /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= Q ==> psi x = Cx(&1)) /\
       w IN ring_carrier k
       ==> ?e. &0 < e /\
               !x z. x IN ring_carrier k /\ z IN ring_carrier k /\
                     nv(ring_sub k x z) < e
                     ==> psi(ring_mul k x w) = psi(ring_mul k z w)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN `&0 <= (nv:A->real) w` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
    EXISTS_TAC `Q / ((nv:A->real) w + &1)` THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= (x:real) ==> &0 < x + &1`] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul k x w = ring_add k (ring_mul k (ring_sub k x z) w)
                                     (ring_mul k (z:A) w)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
    MATCH_MP_TAC(COMPLEX_RING `a = Cx(&1) ==> a * b = b`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB] THEN
    SUBGOAL_THEN `&0 <= (nv:A->real)(ring_sub k x z)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_SUB]; ALL_TAC] THEN
    UNDISCH_TAC `(nv:A->real)(ring_sub k x z) < Q / (nv w + &1)` THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ;
                 REAL_ARITH `&0 <= (x:real) ==> &0 < x + &1`] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(a:real) * b <= a * (b + &1) ==> a * (b + &1) < Q ==> a * b <= Q`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC); in
  let a270_indlc = prove
   (`!(k:A ring) (nv:A->real) (c:A) (rho:real) (x:A) (z:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       c IN ring_carrier k /\ x IN ring_carrier k /\ z IN ring_carrier k /\
       nv(ring_sub k x z) < rho
       ==> (nv(ring_sub k x c) <= rho <=> nv(ring_sub k z c) <= rho)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN `(nv:A->real)(ring_sub k z x) < rho` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `z:A`; `x:A`]
       ABSOLUTE_VALUE_SUB) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (z:A)`; `ring_sub k z (c:A)`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k z (x:A)`; `ring_sub k x (c:A)`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    ASM_SIMP_TAC[RING_SUB; RING_RULE
     `ring_add (k:A ring) (ring_sub k a b) (ring_sub k b c) = ring_sub k a c`]
       THEN
    ASM_REAL_ARITH_TAC); in
  let a270_lin = prove
   (`!(m:A measure_space) (h:B->A->complex) (f:A->complex) (w:B->complex) S.
       FINITE S /\ (!c. c IN S ==> measure_integrable m (h c)) /\
       (!x. x IN measure_carrier m ==> f x = vsum S (\c. w c * h c x))
       ==> measure_integrable m f /\
           measure_integral m f = vsum S (\c. w c * measure_integral m (h c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\c:B x:A. (w:B->complex) c * h c x`;
                   `S:B->bool`] MEASURE_INTEGRAL_VSUM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `(h:B->A->complex) c`;
        `(w:B->complex) c`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. vsum S (\c:B. (w:B->complex) c
      * h c x)`;
                   `f:A->complex`] MEASURE_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
       ASM_SIMP_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(h:B->A->complex) c`; `(w:B->complex)
      c`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN ASM_SIMP_TAC[]); in
  let a270_indint = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (Q:real) (c:A) (rho:real) (z:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!s. compact_in top {x | x IN ring_carrier k /\ nv x <= s}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= Q ==> psi x = Cx(&1)) /\
       &0 < Q /\ &0 < rho /\ c IN ring_carrier k /\ z IN ring_carrier k
       ==> measure_integrable m
            (\x. (if x IN ring_carrier k /\ nv(ring_sub k x c) <= rho
                  then Cx(&1) else Cx(&0)) * psi(ring_mul k x z))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `psi:A->complex`; `Q:real`; `z:A`]
      a270_psilc) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e1:real`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`e1:real`; `rho:real`] REAL_DOWN2) THEN ASM_REWRITE_TAC[]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`;
      `\x:A. (if x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= rho
              then Cx(&1) else Cx(&0)) * (psi:A->complex)(ring_mul k x z)`;
      `e:real`; `(nv:A->real) c + rho`] a270_lcint) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(psi:A->complex)(ring_mul k x z) = psi(ring_mul k y z)`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
         ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `c:A`; `rho:real`; `x:A`; `y:A`]
        a270_indlc) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (c:A)`; `c:A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
      ASM_SIMP_TAC[RING_SUB; RING_RULE `ring_add (k:A ring) (ring_sub k x c) c
        = x`] THEN
      SUBGOAL_THEN `&0 <= (nv:A->real) c /\ &0 <= nv(ring_sub k x c)` MP_TAC
        THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RING_SUB]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC]); in
  let a270_findint = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (a:A) (mm:int) (y:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\
       a IN ring_carrier k /\ y IN ring_carrier k
       ==> measure_integrable m
            (\z. tate_fourier k psi m
                  (\x. if x IN ring_carrier k /\
                          nv(ring_sub k x a) <= inv(nv p0) zpow (--mm)
                       then Cx(&1) else Cx(&0)) z * psi(ring_mul k z y))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN `&0 < inv(nv(p0:A)) zpow n /\ &0 < inv(nv(p0:A)) zpow (n + mm)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier k
          ==> tate_fourier k psi m
               (\x. if x IN ring_carrier k /\
                       nv(ring_sub k x a) <= inv(nv p0) zpow (--mm)
                    then Cx(&1) else Cx(&0)) z =
              psi(ring_mul k z a) *
              Cx(measure_value m {x | x IN ring_carrier k /\
                                      nv x <= inv(nv p0) zpow (--mm)}) *
              (if nv z <= inv(nv(p0:A)) zpow (n + mm) then Cx(&1) else Cx(&0))`
    (LABEL_TAC "c2") THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
        `m:A measure_space`; `psi:A->complex`; `n:int`; `a:A`; `mm:int`; `w:A`]
        TATE_FOURIER_INDICATOR_BALL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `psi:A->complex`;
      `inv(nv(p0:A)) zpow n`; `a:A`] a270_psilc) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "p1"))) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `psi:A->complex`;
      `inv(nv(p0:A)) zpow n`; `y:A`] a270_psilc) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "p2"))) THEN
    MP_TAC(ISPECL [`min (e1:real) e2`; `inv(nv(p0:A)) zpow (n + mm)`]
      REAL_DOWN2) THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`] a270_lcint) THEN
    MAP_EVERY EXISTS_TAC [`e:real`; `inv(nv(p0:A)) zpow (n + mm)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(psi:A->complex)(ring_mul k u a) = psi(ring_mul k v a) /\
                    psi(ring_mul k u y) = psi(ring_mul k v y)`
                      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [USE_THEN "p1" MATCH_MP_TAC; USE_THEN "p2"
         MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_0 k:A`;
        `inv(nv(p0:A)) zpow (n + mm)`; `u:A`; `v:A`] a270_indlc) THEN
      ASM_SIMP_TAC[RING_SUB_RZERO; RING_0] THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC];
      X_GEN_TAC `u:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]]); in
  let a270_sum = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (f:A->complex) (S:A->bool) (mm:int) (y:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\
       FINITE S /\ S SUBSET ring_carrier k /\
       (!x. x IN ring_carrier k
            ==> f x = vsum S (\c. f c *
                  (if x IN ring_carrier k /\ nv(ring_sub k x c) <= inv(nv p0)
                    zpow (--mm)
                   then Cx(&1) else Cx(&0)))) /\
       y IN ring_carrier k
       ==> tate_fourier k psi m (tate_fourier k psi m f) y =
           Cx(measure_value m {x | x IN ring_carrier k /\ nv x <= inv(nv p0)
             zpow (--mm)}) *
           Cx(measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow (n + mm)}) *
           f(ring_neg k y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(LABEL_TAC "dec" o check (fun th -> is_forall(concl th) &&
      free_in `S:A->bool` (concl th) && free_in `f:A->complex` (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
      check (is_binary "SUBSET" o concl)) THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`; `m:A
      measure_space`]
      TF3_CAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < inv(nv(p0:A)) zpow n /\ &0 < inv(nv(p0:A)) zpow (--mm)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_INV]; ALL_TAC]
      THEN
    SUBGOAL_THEN
     `!w. w IN ring_carrier k
          ==> tate_fourier k psi m f w =
              vsum S (\c. f c * tate_fourier k psi m
                (\x. (if x IN ring_carrier k /\ nv(ring_sub k x c) <=
                  inv(nv(p0:A)) zpow (--mm)
                   then Cx(&1) else Cx(&0))) w)`
    (LABEL_TAC "A") THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN REWRITE_TAC[tate_fourier] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\c:A u:A. (if u IN ring_carrier k /\ nv(ring_sub k u c) <=
          inv(nv(p0:A)) zpow (--mm)
                   then Cx(&1) else Cx(&0)) * (psi:A->complex)(ring_mul k u w)`;
        `\u:A. (f:A->complex) u * (psi:A->complex)(ring_mul k u w)`;
        `f:A->complex`; `S:A->bool`] a270_lin) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
            `m:A measure_space`; `psi:A->complex`; `inv(nv(p0:A)) zpow n`;
              `c:A`;
            `inv(nv(p0:A)) zpow (--mm)`; `w:A`] a270_indint) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]];
          X_GEN_TAC `u:A` THEN DISCH_TAC THEN
          USE_THEN "dec" (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
            [MATCH_MP th (ASSUME `(u:A) IN ring_carrier k`)]) THEN
          SIMP_TAC[ASSUME `FINITE(S:A->bool)`; GSYM VSUM_COMPLEX_RMUL;
            COMPLEX_MUL_ASSOC]];
        SIMP_TAC[]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [tate_fourier] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\c:A v:A. tate_fourier k psi m (\x. (if x IN ring_carrier k /\
        nv(ring_sub k x c) <= inv(nv(p0:A)) zpow (--mm)
                   then Cx(&1) else Cx(&0))) v * (psi:A->complex)(ring_mul k v
                     y)`;
      `\v:A. tate_fourier k psi m (f:A->complex) v * (psi:A->complex)(ring_mul
        k v y)`;
      `f:A->complex`; `S:A->bool`] a270_lin) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
          `m:A measure_space`; `psi:A->complex`; `n:int`; `c:A`; `mm:int`;
            `y:A`]
          a270_findint) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; SIMP_TAC[]];
        X_GEN_TAC `v:A` THEN DISCH_TAC THEN
        USE_THEN "A" (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
          [MATCH_MP th (ASSUME `(v:A) IN ring_carrier k`)]) THEN
        SIMP_TAC[ASSUME `FINITE(S:A->bool)`; GSYM VSUM_COMPLEX_RMUL;
          COMPLEX_MUL_ASSOC]];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
    SUBGOAL_THEN `ring_neg k (y:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    USE_THEN "dec" (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o
      RAND_CONV)
      [MATCH_MP th (ASSUME `ring_neg k (y:A) IN ring_carrier k`)]) THEN
    SIMP_TAC[ASSUME `FINITE(S:A->bool)`; GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`; `psi:A->complex`; `n:int`; `c:A`; `mm:int`; `y:A`]
      a268_ffb) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tate_fourier] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `(nv:A->real)(ring_sub k (ring_neg k y) c) = nv(ring_add k c
      y)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_sub k (ring_neg k y) (c:A) = ring_neg k (ring_add k c
       y)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[] THEN RING_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_add k c (y:A)`]
        ABSOLUTE_VALUE_NEG) THEN
      ASM_SIMP_TAC[RING_ADD];
      ASM_REWRITE_TAC[COMPLEX_MUL_AC]]); in
  let a270_pconst = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (mm:int).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\ &0 <= mm
       ==> Cx(measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow (--(mm + &1))}) *
           Cx(measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow (n + (mm + &1))}) =
           Cx(measure_value m {x | x IN ring_carrier k /\ nv x <= &1} *
              measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow n})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN `&1 < inv(nv(p0:A))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(nv(p0:A)) zpow (--mm)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `inv(nv(p0:A)) zpow (--mm) <= inv(nv p0) zpow (--(&0))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[a268_zlt] THEN UNDISCH_TAC `&0:int <= mm` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`; `(\x:A. if x IN
      ring_carrier k /\ nv(ring_sub k x (ring_0 k)) <= inv(nv(p0:A)) zpow
        (--(&0)) then Cx(&1) else Cx(&0))`;
      `inv(nv(p0:A)) zpow (--mm)`; `&1:real`] a269_dec) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_0 k:A`;
          `inv(nv(p0:A)) zpow (--(&0))`; `u:A`; `v:A`] a270_indlc) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_0] THEN ASM_REAL_ARITH_TAC;
          DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
        X_GEN_TAC `u:A` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        ASM_SIMP_TAC[RING_SUB_RZERO; INT_NEG_0; REAL_ZPOW_0] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `S:A->bool` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> (if x IN ring_carrier k /\ nv(ring_sub k x (ring_0 k)) <=
            inv(nv(p0:A)) zpow (--(&0)) then Cx(&1) else Cx(&0)) = vsum S (\c.
              (if c IN ring_carrier k /\ nv(ring_sub k c (ring_0 k)) <=
                inv(nv(p0:A)) zpow (--(&0)) then Cx(&1) else Cx(&0)) *
                (if x IN ring_carrier k /\
                    nv(ring_sub k x c) <= inv(nv(p0:A)) zpow (--(mm + &1))
                 then Cx(&1) else Cx(&0)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(c:A) IN S`; `(S:A->bool) SUBSET ring_carrier
         k`] THEN
        SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `ring_sub k u (c:A)`;
        `--mm:int`] a268_disc) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `--mm - &1:int = --(mm + &1)`] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`; `psi:A->complex`; `n:int`; `(\x:A. if x IN
        ring_carrier k /\ nv(ring_sub k x (ring_0 k)) <= inv(nv(p0:A)) zpow
          (--(&0)) then Cx(&1) else Cx(&0))`; `S:A->bool`;
      `mm + &1:int`; `ring_0 k:A`] a270_sum) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`; `psi:A->complex`; `n:int`; `ring_0 k:A`; `&0:int`;
      `ring_0 k:A`] a268_ffb) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun ffb -> DISCH_THEN(fun sm -> MP_TAC(TRANS (SYM sm) ffb))) THEN
    SIMP_TAC[ASSUME `absolute_value k (nv:A->real)`; RING_NEG_0;
      RING_SUB_RZERO; RING_ADD_LZERO; RING_0; ABSOLUTE_VALUE_0;
      INT_NEG_0; REAL_ZPOW_0; INT_ADD_RID; REAL_POS; COMPLEX_MUL_RID;
        CX_MUL]); in
  prove
    (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (f:A->complex) (y:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\
       schwartz_bruhat top f /\ y IN ring_carrier k
       ==> tate_fourier k psi m (tate_fourier k psi m f) y =
           Cx(measure_value m {x | x IN ring_carrier k /\ nv x <= &1} *
              measure_value m {x | x IN ring_carrier k /\
                                   nv x <= inv(nv p0) zpow n}) *
           f(ring_neg k y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `top:A topology`)) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `f:A->complex`] TF3_BND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC)
      THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `f:A->complex`;
      `{x | x IN ring_carrier k /\ (nv:A->real) x <= R}`] TF3_UNIF) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM] THEN
      UNDISCH_TAC `schwartz_bruhat (mtopology(absolute_value_metric k
        (nv:A->real))) (f:A->complex)` THEN
      SIMP_TAC[schwartz_bruhat];
      DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`nv(p0:A):real`; `e:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `mtopology(absolute_value_metric
      k (nv:A->real))`; `f:A->complex`;
      `inv(nv(p0:A)) zpow (--(&N))`; `R:real`] a269_dec) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV; REAL_INV_INV] THEN
      ASM_SIMP_TAC[REAL_POW_LT] THEN
      MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`v:A`; `ring_sub k u (v:A)`]) THEN
      ASM_SIMP_TAC[RING_SUB; RING_RULE `ring_add (k:A ring) (ring_sub k u v) v
        = u`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `S:A->bool` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> f x = vsum S (\c. (f:A->complex) c *
                (if x IN ring_carrier k /\
                    nv(ring_sub k x c) <= inv(nv(p0:A)) zpow (--(&N + &1))
                 then Cx(&1) else Cx(&0)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(c:A) IN S`; `(S:A->bool) SUBSET ring_carrier
         k`] THEN
        SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `ring_sub k u (c:A)`;
        `--(&N):int`] a268_disc) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `--(&N) - &1:int = --(&N + &1)`] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`;
      `mtopology(absolute_value_metric k (nv:A->real))`;
      `m:A measure_space`; `psi:A->complex`; `n:int`; `f:A->complex`;
        `S:A->bool`;
      `&N + &1:int`; `y:A`] a270_sum) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN
      SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`;
      `mtopology(absolute_value_metric k (nv:A->real))`;
      `m:A measure_space`; `psi:A->complex`; `n:int`; `&N:int`] a270_pconst)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[INT_POS] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* C5: Fourier inversion with the normalized constant q^n * mu(O)^2 for a *)
(* Schwartz-Bruhat function; q = the residue count CARD of the classes {z *)
(* IN O | nv(z - x) < &1}, x IN O, O = {nv <= &1}.                        *)

let TATE_FOURIER_FOURIER_SCHWARTZ_BRUHAT_NORM =
  (* local helpers (copies; see the C4 section) *)
  let TF3_COVER = prove
   (`!(top:A topology) K (g:A->A->bool).
       compact_in top K /\ (!x. x IN K ==> open_in top (g x) /\ x IN g x)
       ==> ?K'. FINITE K' /\ K' SUBSET K /\
                !x. x IN K ==> ?a. a IN K' /\ x IN g a`,
    (* Multivariate/metric.ml *)
    ACCEPT_TAC COMPACT_IN_IMP_FINITE_POINTED_SUBCOVER); in
  let a268_zlt = prove
   (`!x a b. &1 < x
             ==> (x zpow a < x zpow b <=> a < b) /\
                 (x zpow a <= x zpow b <=> a <= b)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!a b. a < b ==> x zpow a < x zpow b` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_MONO_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a b. a <= b ==> x zpow a <= x zpow b` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_MONO THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_MESON_TAC[REAL_NOT_LT; INT_NOT_LT; REAL_NOT_LE; INT_NOT_LE]); in
  let a268_disc = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (z:A) (mm:int).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       z IN ring_carrier k
       ==> (nv z < inv(nv p0) zpow mm <=> nv z <= inv(nv p0) zpow (mm - &1))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 < inv(nv(p0:A))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `z:A = ring_0 k` THENL
     [ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
      SUBGOAL_THEN `&0 < inv(nv(p0:A))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST1_TAC) THEN
    SUBGOAL_THEN `nv(p0:A) zpow j = inv(nv p0) zpow (--j)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ZPOW_INV; REAL_ZPOW_NEG; REAL_INV_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[a268_zlt] THEN INT_ARITH_TAC); in
  let a269_cind = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (m:A measure_space) (c:A)
     (e:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       c IN ring_carrier k
       ==> compact_in top {x | x IN ring_carrier k /\ nv(ring_sub k x c) <= e}
         /\
           measure_integrable m (\x. if x IN ring_carrier k /\ nv(ring_sub k x
             c) <= e
                                     then Cx(&1) else Cx(&0)) /\
           measure_integral m (\x. if x IN ring_carrier k /\ nv(ring_sub k x
             c) <= e
                                   then Cx(&1) else Cx(&0)) =
           Cx(measure_value m {x | x IN ring_carrier k /\ nv(ring_sub k x c)
             <= e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN
     `compact_in top {x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c)
       <= e}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
      EXISTS_TAC `{x | x IN ring_carrier k /\ (nv:A->real) x <= max (nv c) e}`
        THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC
         THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (c:A)`; `c:A`] o CONJUNCT2 o
          GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
        ASM_SIMP_TAC[RING_SUB; RING_RULE `ring_add (k:A ring) (ring_sub k x c)
          c = x`] THEN
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
         `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e} =
          mcball (absolute_value_metric k nv) (c,e)`
        SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[CLOSED_IN_MCBALL]] THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; mcball; EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ABSOLUTE_VALUE_SUB]];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e} IN
       measure_finite m`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) (top:A topology) (m:A
       measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e}`;
        `Cx(&1)`]
      MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID]); in
  let a272_tr = prove
   (`!(k:A ring) (top:A topology) (m:A measure_space) (h:A->complex) b.
       haar_measure (ring_additive_group k) top m /\ b IN ring_carrier k
       ==> measure_integral m (\x. h(ring_add k b x)) = measure_integral m h`,
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL [`ring_add k (b:A)`; `ring_carrier k:A->bool`;
      `m:A measure_space`; `h:A->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ASM_SIMP_TAC[RING_ADD; o_DEF; ETA_AX]) in
  let a272_tball = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (m:A measure_space) (c:A)
      (e:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       c IN ring_carrier k
       ==> measure_integral m (\x. if x IN ring_carrier k /\
                                      nv(ring_sub k x c) <= e
                                   then Cx(&1) else Cx(&0)) =
           Cx(measure_value m {x | x IN ring_carrier k /\ nv x <= e})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = ring_carrier k`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; left_invariant_measure;
        RING_ADDITIVE_GROUP]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `top:A topology`; `m:A measure_space`;
      `\x:A. if x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e
             then Cx(&1) else Cx(&0)`; `c:A`] a272_tr) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`;
      `m:A measure_space`; `ring_0 k:A`; `e:real`] a269_cind) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    SUBGOAL_THEN `{x | x IN ring_carrier k /\
                  (nv:A->real)(ring_sub k x (ring_0 k)) <= e}
        =
                  {x:A | x IN ring_carrier k /\ nv x <= e}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[RING_SUB_RZERO];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC(GEN_ALL(DISCH_ALL(CONJUNCT2(UNDISCH(SPEC_ALL
      MEASURE_INTEGRAL_EQ_ON))))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB_RZERO;
                 RING_RULE `ring_sub (k:A ring) (ring_add k c x) c = x`]) in
  let a272_fin = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (r:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       (!s. compact_in top {x | x IN ring_carrier k /\ nv x <= s}) /\ &0 < r
       ==> FINITE {{z | z IN ring_carrier k /\ nv z <= r /\
                        nv(ring_sub k z x) < r} |
                   x | x IN ring_carrier k /\ nv x <= r}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN
     `!x a c. x IN ring_carrier k /\ a IN ring_carrier k /\
              c IN ring_carrier k /\
              (nv:A->real)(ring_sub k x a) < r /\ nv(ring_sub k a c) < r
              ==> nv(ring_sub k x c) < r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (a:A)`; `ring_sub k a (c:A)`] o
        CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
      ASM_SIMP_TAC[RING_SUB; RING_RULE
       `ring_add (k:A ring) (ring_sub k x a) (ring_sub k a c) =
        ring_sub k x c`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x y. x IN ring_carrier k /\ y IN ring_carrier k
                        ==> (nv:A->real)(ring_sub k x y) = nv(ring_sub k y x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`absolute_value_metric k (nv:A->real)`; `x:A`; `y:A`]
        MDIST_SYM) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top:A topology`;
      `{x | x IN ring_carrier k /\ (nv:A->real) x <= r}`;
      `\x:A. mball (absolute_value_metric k nv) (x,r)`] TF3_COVER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[OPEN_IN_MBALL; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
      STRIP_TAC THEN MATCH_MP_TAC CENTRE_IN_MBALL THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V0:A->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_MBALL] THEN SIMP_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\x:A. {z | z IN ring_carrier k /\ nv z <= r /\
                                  (nv:A->real)(ring_sub k z x) < r}) V0` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `D:A->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2
      STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
    ASM_SMT_TAC[]) in
  let a272_clsint = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (n:int) (x:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
       ==> measure_integrable m
            (\z. if z IN {z | z IN ring_carrier k /\
                              nv z <= inv(nv p0) zpow n /\
                              nv(ring_sub k z x) < inv(nv p0) zpow n}
                 then Cx(&1) else Cx(&0)) /\
           measure_integral m
            (\z. if z IN {z | z IN ring_carrier k /\
                              nv z <= inv(nv p0) zpow n /\
                              nv(ring_sub k z x) < inv(nv p0) zpow n}
                 then Cx(&1) else Cx(&0)) =
           Cx(measure_value m {z | z IN ring_carrier k /\
                                   nv z <= inv(nv p0) zpow (n - &1)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN {z | z IN ring_carrier k /\ nv z <= inv(nv p0) zpow n /\
                    nv(ring_sub k z x) < inv(nv p0) zpow n} <=>
          z IN ring_carrier k /\
          (nv:A->real)(ring_sub k z x) <= inv(nv p0) zpow (n - &1)`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `z:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(z:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `ring_sub k z (x:A)`;
        `n:int`] a268_disc) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k z (x:A)`; `x:A`] o
        CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
      ASM_SIMP_TAC[RING_SUB;
        RING_RULE `ring_add (k:A ring) (ring_sub k z x) x = z`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`;
        `m:A measure_space`; `x:A`; `inv(nv(p0:A)) zpow (n - &1)`] a269_cind);
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`;
        `m:A measure_space`; `x:A`; `inv(nv(p0:A)) zpow (n - &1)`]
        a272_tball)] THEN
    ASM_SIMP_TAC[]) in
  let a272_ptw = prove
   (`!(k:A ring) (nv:A->real) (r:real) (x:A).
       field k /\ nonarchimedean_absolute_value k nv /\ &0 < r /\
       x IN ring_carrier k
       ==> vsum {{z | z IN ring_carrier k /\ nv z <= r /\
                      nv(ring_sub k z c) < r} |
                 c | c IN ring_carrier k /\ nv c <= r}
                (\D. if x IN D then Cx(&1) else Cx(&0)) =
           (if nv x <= r then Cx(&1) else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN
     `!u a c. u IN ring_carrier k /\ a IN ring_carrier k /\
              c IN ring_carrier k /\
              (nv:A->real)(ring_sub k u a) < r /\ nv(ring_sub k a c) < r
              ==> nv(ring_sub k u c) < r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k u (a:A)`; `ring_sub k a (c:A)`] o
        CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
      ASM_SIMP_TAC[RING_SUB; RING_RULE
       `ring_add (k:A ring) (ring_sub k u a) (ring_sub k a c) =
        ring_sub k u c`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!u w. u IN ring_carrier k /\ w IN ring_carrier k
                        ==> (nv:A->real)(ring_sub k u w) = nv(ring_sub k w u)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`absolute_value_metric k (nv:A->real)`; `u:A`; `w:A`]
        MDIST_SYM) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(nv:A->real)(ring_sub k x x) < r` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`absolute_value_metric k (nv:A->real)`; `x:A`]
        MDIST_REFL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THENL
     [TRANS_TAC EQ_TRANS
       `vsum {{z | z IN ring_carrier (k:A ring) /\ (nv:A->real) z <= r /\
                   nv(ring_sub k z c) < r} |
              c | c IN ring_carrier k /\ nv c <= r}
             (\D. if D = {z | z IN ring_carrier k /\ nv z <= r /\
                              nv(ring_sub k z x) < r}
                  then Cx(&1) else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
        X_GEN_TAC `c:A` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `c:A` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[]]) in
  let a272_split = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (n:int).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r})
       ==> FINITE {{z | z IN ring_carrier k /\ nv z <= inv(nv p0) zpow n /\
                   nv(ring_sub k z c) < inv(nv p0) zpow n} |
              c | c IN ring_carrier k /\ nv c <= inv(nv p0) zpow n} /\
           measure_value m {x | x IN ring_carrier k /\ nv x <= inv(nv p0) zpow
               n} =
           &(CARD {{z | z IN ring_carrier k /\ nv z <= inv(nv p0) zpow n /\
                   nv(ring_sub k z c) < inv(nv p0) zpow n} |
              c | c IN ring_carrier k /\ nv c <= inv(nv p0) zpow n}) *
           measure_value m {x | x IN ring_carrier k /\
                                nv x <= inv(nv p0) zpow (n - &1)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < inv(nv(p0:A)) zpow n` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_ZPOW_LT THEN ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = ring_carrier k`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; left_invariant_measure;
        RING_ADDITIVE_GROUP]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC a272_fin THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[GSYM CX_INJ] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`;
      `m:A measure_space`; `ring_0 k:A`; `inv(nv(p0:A)) zpow n`]
      a272_tball) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `measure_integral m
       (\x. vsum {{z | z IN ring_carrier (k:A ring) /\ (nv:A->real) z <=
           inv(nv(p0:A)) zpow n /\
                   nv(ring_sub k z c) < inv(nv p0) zpow n} |
              c | c IN ring_carrier k /\ nv c <= inv(nv p0) zpow n} (\D. if x
                  IN D then Cx(&1) else Cx(&0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GEN_ALL(DISCH_ALL(CONJUNCT2(UNDISCH(SPEC_ALL
        MEASURE_INTEGRAL_EQ_ON))))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_SUB_RZERO; a272_ptw];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\D:A->bool. \x:A. if x IN D then Cx(&1) else Cx(&0)`;
      `{{z | z IN ring_carrier (k:A ring) /\ (nv:A->real) z <= inv(nv(p0:A))
          zpow n /\
                   nv(ring_sub k z c) < inv(nv p0) zpow n} |
              c | c IN ring_carrier k /\ nv c <= inv(nv p0) zpow n}`]
                  MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
        `m:A measure_space`; `n:int`; `c:A`] a272_clsint) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    TRANS_TAC EQ_TRANS
     `vsum {{z | z IN ring_carrier (k:A ring) /\ (nv:A->real) z <=
         inv(nv(p0:A)) zpow n /\
                   nv(ring_sub k z c) < inv(nv p0) zpow n} |
              c | c IN ring_carrier k /\ nv c <= inv(nv p0) zpow n}
                  (\D:A->bool. Cx(measure_value m
        {z | z IN ring_carrier k /\ nv z <= inv(nv p0) zpow (n - &1)}))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `c:A` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
        `m:A measure_space`; `n:int`; `c:A`] a272_clsint) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; CX_MUL]]) in
  let a273_cls = prove
   (`!(k:A ring) (nv:A->real) u x r.
       field k /\ absolute_value k nv /\ u IN ring_carrier k /\
       ~(u = ring_0 k) /\ x IN ring_carrier k
       ==> IMAGE (ring_mul k u)
             {z | z IN ring_carrier k /\ nv z <= r /\ nv(ring_sub k z x) < r} =
           {w | w IN ring_carrier k /\ nv w <= nv u * r /\
                nv(ring_sub k w (ring_mul k u x)) < nv u * r}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (nv:A->real) u` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN ring_carrier k
            ==> nv(ring_mul k u z) = (nv:A->real) u * nv z /\
                nv(ring_sub k (ring_mul k u z) (ring_mul k u x)) =
                nv u * nv(ring_sub k z x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [ASM_MESON_TAC[ABSOLUTE_VALUE_MUL];
        ASM_SIMP_TAC[RING_RULE
         `ring_sub (k:A ring) (ring_mul k u z) (ring_mul k u x) =
          ring_mul k u (ring_sub k z x)`] THEN
        ASM_MESON_TAC[ABSOLUTE_VALUE_MUL; RING_SUB]];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `w:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_MUL; REAL_LE_LMUL_EQ; REAL_LT_LMUL_EQ];
      STRIP_TAC THEN EXISTS_TAC `ring_mul k (ring_inv k u) (w:A)` THEN
      SUBGOAL_THEN `ring_mul k u (ring_mul k (ring_inv k u) w) = (w:A)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_LID];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul k (ring_inv k u) (w:A) IN ring_carrier k`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k (ring_inv k u) (w:A)`) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      ASM_MESON_TAC[REAL_LE_LMUL_EQ; REAL_LT_LMUL_EQ]]) in
  let a273_cscl = prove
   (`!(k:A ring) (nv:A->real) u r.
       field k /\ absolute_value k nv /\ u IN ring_carrier k /\
       ~(u = ring_0 k)
       ==> {{z | z IN ring_carrier k /\ nv z <= nv u * r /\
                 nv(ring_sub k z x) < nv u * r} |
            x | x IN ring_carrier k /\ nv x <= nv u * r} =
           IMAGE (IMAGE (ring_mul k u))
            {{z | z IN ring_carrier k /\ nv z <= r /\ nv(ring_sub k z x) < r} |
             x | x IN ring_carrier k /\ nv x <= r}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (nv:A->real) u` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `D:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `ring_mul k u (ring_mul k (ring_inv k u) y) = (y:A) /\
        ring_mul k (ring_inv k u) y IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_LID;
                     RING_MUL];
        ALL_TAC] THEN
      EXISTS_TAC
       `{z | z IN ring_carrier k /\ (nv:A->real) z <= r /\
             nv(ring_sub k z (ring_mul k (ring_inv k u) (y:A))) < (r:real)}`
                 THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[a273_cls]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul k (ring_inv k u) (y:A)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `u:A`;
                     `ring_mul k (ring_inv k u) (y:A)`] ABSOLUTE_VALUE_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `(nv:A->real) y <= nv u * r` THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_LMUL_EQ];
      DISCH_THEN(X_CHOOSE_THEN `E:A->bool` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))))
            THEN
      EXISTS_TAC `ring_mul k u (x:A)` THEN
      ASM_SIMP_TAC[a273_cls; RING_MUL; ABSOLUTE_VALUE_MUL; REAL_LE_LMUL_EQ]]) in
  let a272_cscale = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) u r.
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       (!s. compact_in top {x | x IN ring_carrier k /\ nv x <= s}) /\
       u IN ring_carrier k /\ ~(u = ring_0 k) /\ &0 < r
       ==> CARD {{z | z IN ring_carrier k /\ nv z <= nv u * r /\
                      nv(ring_sub k z x) < nv u * r} |
                 x | x IN ring_carrier k /\ nv x <= nv u * r} =
           CARD {{z | z IN ring_carrier k /\ nv z <= r /\
                      nv(ring_sub k z x) < r} |
                 x | x IN ring_carrier k /\ nv x <= r}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    ASM_SIMP_TAC[a273_cscl] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC a272_fin THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `!D:A->bool. D SUBSET ring_carrier k
                  ==> IMAGE (ring_mul k (ring_inv k u)) (IMAGE (ring_mul k u)
                      D) =
                      D`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
      X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`D1:A->bool`; `D2:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `D1 SUBSET ring_carrier k /\ D2 SUBSET ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[]) in
  let a273_cstep = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) p0 n.
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       (!s. compact_in top {x | x IN ring_carrier k /\ nv x <= s}) /\
       p0 IN ring_carrier k /\ &0 < nv p0
       ==> CARD {{z | z IN ring_carrier k /\ nv z <= inv(nv p0) zpow n /\
                      nv(ring_sub k z x) < inv(nv p0) zpow n} |
                 x | x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n} =
           CARD {{z | z IN ring_carrier k /\ nv z <= inv(nv p0) zpow (n + &1) /\
                      nv(ring_sub k z x) < inv(nv p0) zpow (n + &1)} |
                 x | x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1)}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN `inv(nv p0) zpow n = nv(p0:A) * inv(nv p0) zpow (n + &1)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_INV_EQ_0; REAL_LT_IMP_NZ; REAL_ZPOW_1]
         THEN
      UNDISCH_TAC `&0 < (nv:A->real) p0` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC a272_cscale THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&0 < (nv:A->real) p0` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL];
      ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_INV_EQ]]) in
  let a273_intconst = prove
   (`!f:int->B. (!n. f n = f(n + &1)) ==> !n. f n = f(&0)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!j. (f:int->B)(&j) = f(&0) /\ f(--(&j)) = f(&0)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[INT_NEG_0; ADD1; GSYM INT_OF_NUM_ADD] THEN
      ASM_MESON_TAC[INT_ARITH `--(&j + &1) + &1:int = --(&j)`];
      GEN_TAC THEN DISJ_CASES_TAC(SPEC `n:int` INT_IMAGE) THEN
      ASM_MESON_TAC[]]) in
  let a273_l5 = prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (n:int).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r})
       ==> measure_value m {x | x IN ring_carrier (k:A ring) /\ (nv:A->real) x
           <= inv(nv p0) zpow n} =
           &(CARD {{z | z IN ring_carrier (k:A ring) /\ (nv:A->real) z <= &1 /\
                nv(ring_sub k z x) < &1} |
               x | x IN ring_carrier k /\ nv x <= &1}) zpow n * measure_value m
                   {x | x IN ring_carrier k /\ nv x <= &1}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(ISPEC `\n:int. CARD {{z | z IN ring_carrier (k:A ring) /\
        (nv:A->real) z <= inv(nv p0) zpow n /\
                nv(ring_sub k z x) < inv(nv p0) zpow n} |
               x | x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n}`
                   a273_intconst) THEN
    BETA_TAC THEN REWRITE_TAC[REAL_ZPOW_0] THEN ANTS_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC a273_cstep THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN `~(CARD {{z | z IN ring_carrier (k:A ring) /\ (nv:A->real) z
        <= &1 /\
                nv(ring_sub k z x) < &1} |
               x | x IN ring_carrier k /\ nv x <= &1} = 0)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `nv:A->real`; `top:A topology`;
                    `&1:real`] a272_fin)
         THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN SIMP_TAC[CARD_EQ_0] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `ring_0 k:A` THEN
      REWRITE_TAC[RIGHT_EXISTS_AND_THM; EXISTS_REFL] THEN
      ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; REAL_POS];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\n:int. measure_value m {x | x IN ring_carrier (k:A ring) /\
        (nv:A->real) x <= inv(nv p0) zpow n} *
                   inv(&(CARD {{z | z IN ring_carrier (k:A ring) /\
                       (nv:A->real) z <= &1 /\
                nv(ring_sub k z x) < &1} |
               x | x IN ring_carrier k /\ nv x <= &1})) zpow n` a273_intconst)
                   THEN
    BETA_TAC THEN REWRITE_TAC[REAL_ZPOW_0; REAL_MUL_RID] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:int` THEN
      MP_TAC(SPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
        `m:A measure_space`; `i + &1:int`] a272_split) THEN
      ASM_REWRITE_TAC[INT_ARITH `(i + &1) - &1:int = i`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `~(&(CARD {{z | z IN ring_carrier (k:A ring) /\ (nv:A->real)
          z <= &1 /\
                nv(ring_sub k z x) < &1} |
               x | x IN ring_carrier k /\ nv x <= &1}) = (&0:real))`
      MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
      SIMP_TAC[REAL_ZPOW_ADD; REAL_ZPOW_1; REAL_INV_EQ_0] THEN
      MATCH_ACCEPT_TAC(REAL_FIELD
       `!q a z. ~(q = &0) ==> a * z = (q * a) * (z * inv q)`);
      DISCH_THEN(MP_TAC o SPEC `n:int`)] THEN
    REWRITE_TAC[REAL_ZPOW_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `&0 < &(CARD {{z | z IN ring_carrier (k:A ring) /\
        (nv:A->real) z <= &1 /\
                nv(ring_sub k z x) < &1} |
               x | x IN ring_carrier k /\ nv x <= &1}) zpow n` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_OF_NUM_LT; ARITH_RULE `0 < q <=> ~(q =
         0)`];
      MATCH_ACCEPT_TAC(REAL_FIELD `!q a. &0 < q ==> a = q * (a * inv q)`)]) in
  prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (f:A->complex) (y:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\
       schwartz_bruhat top f /\ y IN ring_carrier k
       ==> tate_fourier k psi m (tate_fourier k psi m f) y =
           Cx(&(CARD {{z | z IN ring_carrier k /\ nv z <= &1 /\
                           nv(ring_sub k z x) < &1} |
                      x | x IN ring_carrier k /\ nv x <= &1}) zpow n *
              measure_value m {x | x IN ring_carrier k /\ nv x <= &1} pow 2) *
           f(ring_neg k y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`; `psi:A->complex`; `n:int`; `f:A->complex`; `y:A`]
      TATE_FOURIER_FOURIER_SCHWARTZ_BRUHAT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`; `n:int`] a273_l5) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_POW_2; REAL_MUL_AC]);;

(* C6: C5 at the indicator of a closed ball. *)

let TATE_FOURIER_FOURIER_INDICATOR_BALL =
  (* local helpers (copies; see the C4 section) *)
  let a269_cind = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (m:A measure_space) (c:A)
     (e:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       c IN ring_carrier k
       ==> compact_in top {x | x IN ring_carrier k /\ nv(ring_sub k x c) <= e}
         /\
           measure_integrable m (\x. if x IN ring_carrier k /\ nv(ring_sub k x
             c) <= e
                                     then Cx(&1) else Cx(&0)) /\
           measure_integral m (\x. if x IN ring_carrier k /\ nv(ring_sub k x
             c) <= e
                                   then Cx(&1) else Cx(&0)) =
           Cx(measure_value m {x | x IN ring_carrier k /\ nv(ring_sub k x c)
             <= e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN
     `compact_in top {x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c)
       <= e}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
      EXISTS_TAC `{x | x IN ring_carrier k /\ (nv:A->real) x <= max (nv c) e}`
        THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC
         THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (c:A)`; `c:A`] o CONJUNCT2 o
          GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
        ASM_SIMP_TAC[RING_SUB; RING_RULE `ring_add (k:A ring) (ring_sub k x c)
          c = x`] THEN
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
         `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e} =
          mcball (absolute_value_metric k nv) (c,e)`
        SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[CLOSED_IN_MCBALL]] THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; mcball; EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ABSOLUTE_VALUE_SUB]];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e} IN
       measure_finite m`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) (top:A topology) (m:A
       measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `{x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x c) <= e}`;
        `Cx(&1)`]
      MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID]); in
  let a270_indlc = prove
   (`!(k:A ring) (nv:A->real) (c:A) (rho:real) (x:A) (z:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       c IN ring_carrier k /\ x IN ring_carrier k /\ z IN ring_carrier k /\
       nv(ring_sub k x z) < rho
       ==> (nv(ring_sub k x c) <= rho <=> nv(ring_sub k z c) <= rho)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN `(nv:A->real)(ring_sub k z x) < rho` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `z:A`; `x:A`]
       ABSOLUTE_VALUE_SUB) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k x (z:A)`; `ring_sub k z (c:A)`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k z (x:A)`; `ring_sub k x (c:A)`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    ASM_SIMP_TAC[RING_SUB; RING_RULE
     `ring_add (k:A ring) (ring_sub k a b) (ring_sub k b c) = ring_sub k a c`]
       THEN
    ASM_REAL_ARITH_TAC); in
  let a273_sbball = prove
   (`!(k:A ring) (nv:A->real) (top:A topology) (m:A measure_space) (a:A) R.
       field k /\ nonarchimedean_absolute_value k nv /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       a IN ring_carrier k /\ &0 < R
       ==> schwartz_bruhat top
            (\x. if x IN ring_carrier k /\ nv(ring_sub k x a) <= R
                 then Cx(&1) else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SUBGOAL_THEN
     `compact_in (top:A topology)
        {x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x a) <= R}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `top:A topology`;
        `m:A measure_space`; `a:A`; `R:real`] a269_cind) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[schwartz_bruhat] THEN
    ASM_REWRITE_TAC[TOPSPACE_MTOPOLOGY] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:complex->bool` THEN
      ASM_REWRITE_TAC[OPEN_IN_MTOPOLOGY; SUBSET; IN_ELIM_THM; IN_MBALL] THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC `R:real` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `a:A`; `R:real`; `x:A`; `z:A`]
        a270_indlc) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k /\
            ~((if x IN ring_carrier k /\ (nv:A->real)(ring_sub k x a) <= R
               then Cx(&1) else Cx(&0)) = Cx(&0)) <=>
            x IN ring_carrier k /\ nv(ring_sub k x a) <= R`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[CLOSURE_OF_EQ; COMPACT_IN_IMP_CLOSED_IN;
                  HAUSDORFF_SPACE_MTOPOLOGY]) in
  prove
   (`!(k:A ring) (nv:A->real) (p0:A) (top:A topology) (m:A measure_space)
      (psi:A->complex) (n:int) (a:A) (mm:int) (y:A).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ?j:int. nv x = nv p0 zpow j) /\
       top = mtopology(absolute_value_metric k nv) /\
       haar_measure (ring_additive_group k) top m /\
       (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
       (!x z. x IN ring_carrier k /\ z IN ring_carrier k
              ==> psi(ring_add k x z) = psi x * psi z) /\
       (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
            ==> psi x = Cx(&1)) /\
       (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
            ~(psi x = Cx(&1))) /\
       a IN ring_carrier k /\ y IN ring_carrier k
       ==> tate_fourier k psi m
             (tate_fourier k psi m
                (\x. if x IN ring_carrier k /\
                        nv(ring_sub k x a) <= inv(nv p0) zpow (--mm)
                     then Cx(&1) else Cx(&0))) y =
           Cx(&(CARD {{z | z IN ring_carrier k /\ nv z <= &1 /\
                           nv(ring_sub k z x) < &1} |
                      x | x IN ring_carrier k /\ nv x <= &1}) zpow n *
              measure_value m {x | x IN ring_carrier k /\ nv x <= &1} pow 2) *
           (if nv(ring_add k y a) <= inv(nv p0) zpow (--mm)
            then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    MP_TAC(SPECL [`k:A ring`; `nv:A->real`; `p0:A`;
      `mtopology(absolute_value_metric (k:A ring) nv)`;
      `m:A measure_space`; `psi:A->complex`; `n:int`;
      `\x. if x IN ring_carrier k /\
              (nv:A->real)(ring_sub k x a) <= inv(nv p0) zpow (--mm)
           then Cx(&1) else Cx(&0)`; `y:A`]
      TATE_FOURIER_FOURIER_SCHWARTZ_BRUHAT_NORM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC a273_sbball THEN EXISTS_TAC `m:A measure_space` THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_INV_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_NEG; ABSOLUTE_VALUE_NEG; RING_ADD; RING_RULE
     `ring_sub (k:A ring) (ring_neg k y) a = ring_neg k (ring_add k y a)`]);;
