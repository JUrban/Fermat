(* ========================================================================= *)
(* Discriminants of the slice matrices and non-nilpotence of the             *)
(* scalar-slices discriminant. If 2 is a unit of r, the matrix slice_phi r t *)
(* f1 f2 f3 has trace^2 - 4 det = 4 (f1^2 + f2 f3) (SLICE_PHI_DISCRIMINANT). *)
(* If r is a V-ring with 2 a unit and lam is in its maximal ideal, then in   *)
(* scalar_slices_ring r s k xi y no power of the class of 4 (f1^2 + f2 f3),  *)
(* f_i the variable y a0 (i + 3) of a slice a0, lies in the ideal generated  *)
(* by the class of lam (SCALAR_SLICES_DISC_NOT_NILPOTENT): reduce mod the    *)
(* maximal ideal and kill every variable but y a0 4.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/slicedomain.ml";;

let SCALAR_SLICES_DISC_NOT_NILPOTENT =
  let D55_VPRIME = prove
   (`!(r:A ring) v. vring r v ==> prime_ideal r (vfilt r v 1)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[prime_ideal; proper_ideal; PSUBSET;
                   RING_IDEAL_VFILT] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[vfilt; SUBSET; IN_ELIM_THM];
      REWRITE_TAC[EXTENSION; vfilt; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
      ASM_SIMP_TAC[RING_1; VRING_1] THEN
      ASM_SMT_TAC[vring; ARITH_RULE `~(1 <= 0)`];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[vfilt; IN_ELIM_THM] THEN
    ASM_CASES_TAC `x = ring_0 r:A` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `y = ring_0 r:A` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [vring]) THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `1 <= v(ring_mul r x y:A)` THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC) in
  let D55_ZERO_VARS = prove
   (`!(r:A ring) (s:V->bool) (z:V->bool).
          FINITE z
          ==> ?g. ring_homomorphism(powser_ring r s,powser_ring r s) g /\
                  (!c. g(poly_const r c) = poly_const r c) /\
                  (!u. g(poly_var r u) =
                       if u IN z then poly_0 r else poly_var r u)`,
    let ZV0 = prove
     (`!(r:A ring) (x:V). powser_zero_var r x (poly_0 r) = poly_0 r`,
      SIMP_TAC[powser_zero_var; POLY_0; COND_ID; FUN_EQ_THM]) in
    GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL
     [EXISTS_TAC `I:((V->num)->A)->((V->num)->A)` THEN
      REWRITE_TAC[I_THM; NOT_IN_EMPTY; RING_HOMOMORPHISM_I];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `z:V->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `g:((V->num)->A)->((V->num)->A)` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `powser_zero_var r (x:V) o (g:((V->num)->A)->((V->num)->A))` THEN
    ASM_REWRITE_TAC[o_THM; POWSER_ZERO_VAR_CONST; IN_INSERT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (r:A ring) (s:V->bool)` THEN
      ASM_REWRITE_TAC[POWSER_ZERO_VAR_HOMOMORPHISM];
      X_GEN_TAC `u:V` THEN ASM_CASES_TAC `u:V = x` THEN
      ASM_REWRITE_TAC[POWSER_ZERO_VAR_VAR] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[POWSER_ZERO_VAR_VAR; ZV0]]) in
  let D55_FMAP = prove
   (`!(r:A ring) (r':B ring) (h:A->B) (u:V) c.
          ring_homomorphism(r,r') h
          ==> (\p. h o p) (poly_var r u) = poly_var r' u /\
              (c IN ring_carrier r
               ==> (\p. h o p) (poly_const r c:(V->num)->A) =
                   poly_const r' (h c)) /\
              (\p. h o p) (poly_0 r:(V->num)->A) = poly_0 r'`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[poly_var; poly_const; POLY_0; o_DEF; FUN_EQ_THM] THEN
    REPEAT GEN_TAC THEN TRY COND_CASES_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]) in
  prove
 (`!(r:A ring) v (lam:A) (k:X->bool) (xi:X->A) (y:X->num->V) (s:V->bool)
     (a0:X) n.
  vring r v /\ lam IN vfilt r v 1 /\ FINITE k /\ FINITE s /\
  ring_unit r (ring_of_num r 2) /\
  (!a b i j. a IN k /\ b IN k /\ i IN 1..6 /\ j IN 1..6 /\ y a i = y b j
             ==> a = b /\ i = j) /\
  (!a i. a IN k /\ i IN 1..6 ==> y a i IN s) /\
  (!a. a IN k
       ==> xi a IN ring_carrier r /\
           ring_div r (ring_sub r (ring_1 r) (xi a)) (ring_of_num r 2)
             IN vfilt r v 1) /\
  a0 IN k
  ==> ~(ring_pow (scalar_slices_ring r s k xi y)
         (ring_coset (powser_ring r s)
            (ideal_generated (powser_ring r s)
               (UNIONS {slice_relations r (xi a) (y a) | a IN k}))
            (poly_mul r (poly_const r (ring_of_num r 4))
               (poly_add r
                  (poly_mul r (poly_var r (y a0 4)) (poly_var r (y a0 4)))
                  (poly_mul r (poly_var r (y a0 5)) (poly_var r (y a0 6))))))
         n IN
        ideal_generated (scalar_slices_ring r s k xi y)
         {ring_coset (powser_ring r s)
            (ideal_generated (powser_ring r s)
               (UNIONS {slice_relations r (xi a) (y a) | a IN k}))
            (poly_const r lam)})`,
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `jj = ideal_generated (powser_ring r s)
    (UNIONS {slice_relations r ((xi:X->A) a) ((y:X->num->V) a) | a IN k})` THEN
  ABBREV_TAC `q = ring_coset (powser_ring (r:A ring) (s:V->bool)) jj` THEN
  REWRITE_TAC[scalar_slices_ring] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (r:A ring) (s:V->bool)) jj`
  ASSUME_TAC THENL
   [EXPAND_TAC "jj" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC `kf = quotient_ring (r:A ring) (vfilt r v 1)` THEN
  ABBREV_TAC `h = ring_coset (r:A ring) (vfilt r v 1)` THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,kf:(A->bool) ring) h /\
                integral_domain(powser_ring (kf:(A->bool) ring) (s:V->bool))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MP (ISPECL [`r:A ring`; `v:A->num`] D55_VPRIME)
              (ASSUME `vring (r:A ring) v`)) THEN
    MP_TAC(MP (ISPECL [`r:A ring`; `v:A->num`; `1`] RING_IDEAL_VFILT)
              (ASSUME `vring (r:A ring) v`)) THEN
    MAP_EVERY EXPAND_TAC ["kf"; "h"] THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; INTEGRAL_DOMAIN_POWSER_RING;
             INTEGRAL_DOMAIN_QUOTIENT_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `(s:V->bool) DELETE (y:X->num->V) a0 4`] D55_ZERO_VARS) THEN
  ASM_REWRITE_TAC[FINITE_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((V->num)->A)->((V->num)->A)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `kf:(A->bool) ring`; `h:A->(A->bool)`;
                 `s:V->bool`] RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
(ABBREV_TAC `Psi = (\p:(V->num)->A. (h:A->(A->bool)) o p) o
                    (g:((V->num)->A)->((V->num)->A))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),
                      powser_ring (kf:(A->bool) ring) s) Psi`
  ASSUME_TAC THENL
   [EXPAND_TAC "Psi" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (r:A ring) (s:V->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r
         ==> (Psi:((V->num)->A)->((V->num)->(A->bool))) (poly_const r c) =
             poly_const kf (h c)) /\
    (!u. u IN s /\ ~(u = (y:X->num->V) a0 4)
         ==> Psi(poly_var r u) = ring_0(powser_ring kf s)) /\
    Psi(poly_var r (y a0 4)) = poly_var kf (y a0 4)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Psi" THEN REWRITE_TAC[o_THM] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_DELETE; POWSER_RING] THEN
    MP_TAC(ISPECL [`r:A ring`; `kf:(A->bool) ring`; `h:A->(A->bool)`]
      D55_FMAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
(SUBGOAL_THEN
   `!p. p IN jj
        ==> (Psi:((V->num)->A)->((V->num)->(A->bool))) p =
            ring_0(powser_ring kf s)`
  ASSUME_TAC) THENL
 [(SUBGOAL_THEN
     `jj SUBSET ring_kernel(powser_ring (r:A ring) (s:V->bool),
                            powser_ring (kf:(A->bool) ring) s) Psi`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    EXPAND_TAC "jj" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:X` THEN DISCH_TAC THEN
    MP_TAC(SPEC `a:X` (ASSUME
     `!a i. a IN k /\ i IN 1..6 ==> (y:X->num->V) a i IN s`)) THEN
    REWRITE_TAC[IN_NUMSEG; ASSUME `(a:X) IN k`; ASSUME `(a0:X) IN k`] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun n ->
      ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC (mk_small_numeral n) th)))
      [1;2;3;4;5;6]) THEN
    MP_TAC(SPECL [`a:X`; `a0:X`] (ASSUME
     `!a b i j. a IN k /\ b IN k /\ i IN 1..6 /\ j IN 1..6 /\
                (y:X->num->V) a i = y b j ==> a = b /\ i = j`)) THEN
    REWRITE_TAC[IN_NUMSEG; ASSUME `(a:X) IN k`; ASSUME `(a0:X) IN k`] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun n ->
      ASSUME_TAC(REWRITE_RULE[ARITH] (SPECL [mk_small_numeral n; `4`] th)))
      [1;2;3]) THEN
    UNDISCH_THEN
     `!a b i j. a IN k /\ b IN k /\ i IN 1..6 /\ j IN 1..6 /\
                (y:X->num->V) a i = y b j ==> a = b /\ i = j` (K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:X` o check (fun th ->
      can (find_term ((=) `vfilt:A ring->(A->num)->num->A->bool`)) (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `dd = ring_div r (ring_sub r (ring_1 r) ((xi:X->A) a))
                       (ring_of_num r 2)` ) THEN
(SUBGOAL_THEN `(h:A->(A->bool)) (ring_pow r dd 2) = ring_0 kf /\
                  ring_pow r dd 2 IN ring_carrier r`
    STRIP_ASSUME_TAC) THENL
 [(SUBGOAL_THEN `ring_pow (r:A ring) (dd:A) 2 IN vfilt r (v:A->num) 1`
   MP_TAC) THENL
 [(SUBGOAL_THEN `(dd:A) IN ring_carrier r` ASSUME_TAC THENL
          [UNDISCH_TAC `(dd:A) IN vfilt r (v:A->num) 1` THEN
           SIMP_TAC[vfilt; IN_ELIM_THM];
           ALL_TAC] THEN
        ASM_SIMP_TAC[RING_POW_2] THEN
        MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `1`; `1`; `dd:A`; `dd:A`]
          VFILT_MUL) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[vfilt; IN_ELIM_THM] THEN
        MESON_TAC[ARITH_RULE `1 + 1 <= n ==> 1 <= n`]);
(DISCH_TAC THEN
      SUBGOAL_THEN `ring_pow (r:A ring) (dd:A) 2 IN ring_carrier r`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_pow (r:A ring) (dd:A) 2 IN vfilt r (v:A->num) 1` THEN
        SIMP_TAC[vfilt; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["h"; "kf"] THEN
      ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; QUOTIENT_RING_0; RING_IDEAL_VFILT]) THEN
(EXPAND_TAC "h" THEN
      SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_VFILT;
               ASSUME `vring (r:A ring) v`;
               ASSUME `ring_pow (r:A ring) (dd:A) 2 IN ring_carrier r`;
               ASSUME `ring_pow (r:A ring) (dd:A) 2 IN vfilt r (v:A->num) 1`])];
(REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    REWRITE_TAC[slice_relations; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `p:(V->num)->A` THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[POLY_SUB] THEN
    REWRITE_TAC(map (GSYM o ISPECL [`r:A ring`; `s:V->bool`])
                    (tl(CONJUNCTS POWSER_RING))) THEN
    REWRITE_TAC[GSYM ring_sub] THEN ASM_REWRITE_TAC[] THEN
    SLICE_HOM_SIMP_TAC([RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
      RING_SUB_REFL; RING_SUB_RZERO; RING_0; RING_MUL; RING_ADD; RING_SUB;
      RING_POW; POWSER_VAR; POWSER_CONST; POLY_CONST_0] @
      map (GSYM o ISPECL [`kf:(A->bool) ring`; `s:V->bool`])
          (tl(CONJUNCTS POWSER_RING))))];
(MP_TAC(SPECL [`a0:X`; `a0:X`] (ASSUME
   `!a b i j. a IN k /\ b IN k /\ i IN 1..6 /\ j IN 1..6 /\
              (y:X->num->V) a i = y b j ==> a = b /\ i = j`)) THEN
  REWRITE_TAC[IN_NUMSEG; ASSUME `(a0:X) IN k`] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun n ->
    ASSUME_TAC(REWRITE_RULE[ARITH] (SPECL [mk_small_numeral n; `4`] th)))
    [5;6]) THEN
  UNDISCH_THEN
   `!a b i j. a IN k /\ b IN k /\ i IN 1..6 /\ j IN 1..6 /\
              (y:X->num->V) a i = y b j ==> a = b /\ i = j` (K ALL_TAC) THEN
  MP_TAC(SPEC `a0:X` (ASSUME
   `!a i. a IN k /\ i IN 1..6 ==> (y:X->num->V) a i IN s`)) THEN
  REWRITE_TAC[IN_NUMSEG; ASSUME `(a0:X) IN k`] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun n ->
    ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC (mk_small_numeral n) th)))
    [4;5;6]) THEN
  SUBGOAL_THEN `(lam:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(lam:A) IN vfilt r (v:A->num) 1` THEN
    SIMP_TAC[vfilt; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),
                      quotient_ring (powser_ring r s) jj) q`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  ABBREV_TAC `P4 = poly_mul (r:A ring) (poly_const r (ring_of_num r 4))
               (poly_add r
                 (poly_mul r (poly_var r ((y:X->num->V) a0 4))
                             (poly_var r (y a0 4)))
                 (poly_mul r (poly_var r (y a0 5)) (poly_var r (y a0 6))))` THEN
  ABBREV_TAC `L = poly_const (r:A ring) lam:(V->num)->A` THEN
  SUBGOAL_THEN
   `(P4:(V->num)->A) IN ring_carrier(powser_ring r s) /\
    (L:(V->num)->A) IN ring_carrier(powser_ring r s)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P4"; "L"] THEN
    REWRITE_TAC(map (GSYM o ISPECL [`r:A ring`; `s:V->bool`])
                    (tl(CONJUNCTS POWSER_RING))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; POWSER_VAR; POWSER_CONST; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_HOMOMORPHISM_POW; IN_ELIM_THM;
               ring_divides] ) THEN
(MP_TAC(hd(SLICE_HOM_RULES (ASSUME
    `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),
                       quotient_ring (powser_ring r s) jj) q`))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(q:((V->num)->A)->((V->num)->A)->bool) L IN
    ring_carrier(quotient_ring (powser_ring r s) jj) /\
    q P4 IN ring_carrier(quotient_ring (powser_ring r s) jj)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
  REPEAT(DISCH_TAC ORELSE X_GEN_TAC `x:((V->num)->A)->bool`)) THEN
(UNDISCH_TAC `(x:((V->num)->A)->bool) IN
                      ring_carrier(quotient_ring (powser_ring r s) jj)` THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xx:(V->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `ring_sub (powser_ring r s) (ring_pow (powser_ring r s) P4 n)
      (ring_mul (powser_ring r s) L xx) IN (jj:((V->num)->A)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                   `jj:((V->num)->A)->bool`;
                   `ring_pow (powser_ring r s) P4 n:(V->num)->A`;
                   `ring_mul (powser_ring r s) L xx:(V->num)->A`]
           RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SLICE_HOM_SIMP_TAC[];
    ALL_TAC]) THEN
(SUBGOAL_THEN `(h:A->(A->bool)) lam = ring_0 kf` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "kf"] THEN
    SIMP_TAC[RING_COSET_EQ_IDEAL; QUOTIENT_RING_0; RING_IDEAL_VFILT;
             ASSUME `vring (r:A ring) v`; ASSUME `(lam:A) IN ring_carrier r`;
             ASSUME `(lam:A) IN vfilt r (v:A->num) 1`];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ASSUME
   `!p. p IN jj
        ==> (Psi:((V->num)->A)->((V->num)->(A->bool))) p =
            ring_0(powser_ring kf s)`)) THEN
  EXPAND_TAC "L" THEN SLICE_HOM_SIMP_TAC[RING_POW; RING_MUL; POWSER_CONST] THEN
  REWRITE_TAC[POLY_CONST_0] THEN
  REWRITE_TAC(map (GSYM o ISPECL [`kf:(A->bool) ring`; `s:V->bool`])
                  (tl(CONJUNCTS POWSER_RING))) THEN
  SLICE_HOM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_EQ_0; RING_POW; RING_0;
                     INTEGRAL_DOMAIN_POW_EQ_0]) THEN
(SUBGOAL_THEN `~((Psi:((V->num)->A)->((V->num)->(A->bool))) P4 =
                  ring_0(powser_ring kf s))` (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `integral_domain (kf:(A->bool) ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_POWSER_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->(A->bool)) (ring_of_num r 4) = ring_0 kf)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit (r:A ring) (ring_of_num r 4)` ASSUME_TAC THENL
     [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
      ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_UNIT_MUL];
      ALL_TAC] THEN
   SUBGOAL_THEN `~(ring_of_num (r:A ring) 4 IN vfilt r v 1)` MP_TAC THENL
    [REWRITE_TAC[vfilt; IN_ELIM_THM; RING_OF_NUM; DE_MORGAN_THM; NOT_LE] THEN
     MP_TAC(GEN_REWRITE_RULE I [ring_unit]
       (ASSUME `ring_unit (r:A ring) (ring_of_num r 4)`)) THEN
     REWRITE_TAC[RING_OF_NUM] THEN
     DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
     SUBGOAL_THEN
       `~(ring_of_num (r:A ring) 4 = ring_0 r) /\ ~((w:A) = ring_0 r)`
     STRIP_ASSUME_TAC THENL
      [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [vring]
         (ASSUME `vring (r:A ring) v`))) THEN
       UNDISCH_TAC `ring_mul r (ring_of_num r 4) (w:A) = ring_1 r` THEN
       MESON_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_OF_NUM;
                 ASSUME `(w:A) IN ring_carrier r`];
       ALL_TAC] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     MP_TAC(SPECL [`ring_of_num (r:A ring) 4`; `w:A`] (CONJUNCT1(CONJUNCT2
       (GEN_REWRITE_RULE I [vring] (ASSUME `vring (r:A ring) v`))))) THEN
     REWRITE_TAC[RING_OF_NUM; ASSUME `(w:A) IN ring_carrier r`;
       ASSUME `~(ring_of_num (r:A ring) 4 = ring_0 r)`;
       ASSUME `~((w:A) = ring_0 r)`;
       ASSUME `ring_mul r (ring_of_num r 4) (w:A) = ring_1 r`;
       MATCH_MP VRING_1 (ASSUME `vring (r:A ring) v`);
       CONJUNCT1(GEN_REWRITE_RULE I [vring] (ASSUME `vring (r:A ring) v`))] THEN
     ARITH_TAC;
     ALL_TAC] THEN
   MAP_EVERY EXPAND_TAC ["h"; "kf"] THEN
   SIMP_TAC[RING_COSET_EQ_IDEAL; QUOTIENT_RING_0; RING_OF_NUM;
            MATCH_MP RING_IDEAL_VFILT (ASSUME `vring (r:A ring) v`)];
    ALL_TAC] THEN
  EXPAND_TAC "P4" THEN
  REWRITE_TAC(map (GSYM o ISPECL [`r:A ring`; `s:V->bool`])
                  (tl(CONJUNCTS POWSER_RING))) THEN
  SLICE_HOM_SIMP_TAC[RING_MUL; RING_ADD; POWSER_VAR; POWSER_CONST;
    RING_OF_NUM; RING_MUL_LZERO; RING_ADD_RZERO; RING_0;
    INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POWSER_RING] THEN
  SUBGOAL_THEN `~(ring_of_num (kf:(A->bool) ring) 4 = ring_0 kf)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `~((h:A->(A->bool)) (ring_of_num r 4) = ring_0 kf)`) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism (r:A ring,kf) (h:A->(A->bool))`)];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING)] THEN
  REWRITE_TAC[POLY_CONST_EQ_0;
              ASSUME `~(ring_of_num (kf:(A->bool) ring) 4 = ring_0 kf)`] THEN
  DISCH_THEN(MP_TAC o C AP_THM `monomial_var((y:X->num->V) a0 4)`) THEN
  REWRITE_TAC[poly_var; POLY_0] THEN
  MESON_TAC[integral_domain; ASSUME `integral_domain (kf:(A->bool) ring)`])]);;
