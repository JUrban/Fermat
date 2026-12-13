(* ========================================================================= *)
(* Operators on the degree 0 divisor classes of a complex curve and their    *)
(* integer matrices on the period lattice.                                   *)
(*                                                                           *)
(* The setting is the one of CURVE_PIC0_REAL_TORUS: a lattice basis lb (its  *)
(* integer combinations are the period lattice) and the map ee from real     *)
(* 2 n-vectors onto the classes, with the class of a divisor d of degree 0   *)
(* equal to ee r exactly when the Abel-Jacobi image of d is sum_k r k * lb k *)
(* modulo the lattice. Let f be a map of classes that is given on divisors   *)
(* by d |-> cd d, and sm a complex n x n matrix such that u |-> u * sm       *)
(* maps the lattice into itself and the Abel-Jacobi image of cd d is that of *)
(* d times sm modulo the lattice (for the correspondence of two maps of      *)
(* function fields this is CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX, with *)
(* sm the matrix of the correspondence on the regular differentials). Then   *)
(* there is an integer 2 n x 2 n matrix N with lb x * sm = sum_y N x y *     *)
(* lb y, and f (ee r) = ee (r * N) for all r:                                *)
(* CURVE_PIC0_OPERATOR_INTEGER_MATRIX. For the class map of a correspondence *)
(* (j1,j2) the hypotheses are those of                                       *)
(* CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX and                           *)
(* CURVE_PIC0_CORRESPONDENCE: CURVE_PIC0_CORRESPONDENCE_INTEGER_MATRIX.      *)
(* ========================================================================= *)

let mg_lat_corr_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_abel.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/curveconstlspace.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curveconstdiff.ml";;
needs "FLT/curvepullbackdiff.ml";;
needs "FLT/curvedifftrace.ml";;
needs "FLT/curvecorrdiff.ml";;
needs "FLT/curvecorrabel.ml";;
type_invention_error := true;;

let mg_lat_corr_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The period lattice is a subgroup of C^n; sums in a subgroup of C^n.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PERIOD_LATTICE_SUBGROUP = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv n (b:num->(B->B)->bool).
        curve_period_lattice l h (tp,src,cmap,cinv) n b subgroup_of
        product_group {i | i < n} (\i. ring_additive_group complex_ring)`,
  REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED]);;

let COMPLEX_PRODUCT_SUBGROUP_ADD = prove
 (`!n (L:(num->complex)->bool) (a:num->complex) (b:num->complex).
        L subgroup_of
        product_group {i | i < n} (\i. ring_additive_group complex_ring) /\
        RESTRICTION {i | i < n} a IN L /\ RESTRICTION {i | i < n} b IN L
        ==> RESTRICTION {i | i < n} (\i. a i + b i) IN L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_MUL) THEN
  MATCH_MP_TAC(MESON[] `(a:num->complex) = b ==> a IN s ==> b IN s`) THEN
  REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The integer matrix of an operator.                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_OPERATOR_INTEGER_MATRIX = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (p0:B->bool) (lb:num->num->complex)
    (ee:(num->real)->(B->bool)frag->bool) (sm:num->num->complex)
    (f:((B->bool)frag->bool)->(B->bool)frag->bool)
    (cd:(B->bool)frag->(B->bool)frag).
        field l /\
        (!u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b <=>
             ?m:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < 2 * n}
                            (\k. Cx(real_of_int(m k)) * lb k i))) /\
        (!r. ee r IN group_carrier (curve_pic0 (complex_ring,l) h)) /\
        (!r d. d IN group_carrier
                     (free_abelian_group
                       {w | curve_place (complex_ring,l) h w}) /\
               curve_divisor_degree (complex_ring,l) h d = &0
               ==> (right_coset
                     (free_abelian_group
                       {w | curve_place (complex_ring,l) h w})
                     (curve_principal_divisors (complex_ring,l) h INTER
                      {d | curve_divisor_degree (complex_ring,l) h d = &0})
                     d = ee r <=>
                    RESTRICTION {i | i < n}
                     (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                           n b p0 d i -
                          vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) IN
                    curve_period_lattice l h (tp,src,cmap,cinv) n b)) /\
        (!u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b
             ==> RESTRICTION {j | j < n}
                  (\j. vsum {i | i < n} (\i. u i * sm i j)) IN
                 curve_period_lattice l h (tp,src,cmap,cinv) n b) /\
        (!d. d IN group_carrier
                   (free_abelian_group
                     {w | curve_place (complex_ring,l) h w}) /\
             curve_divisor_degree (complex_ring,l) h d = &0
             ==> cd d IN group_carrier
                          (free_abelian_group
                            {w | curve_place (complex_ring,l) h w}) /\
                 curve_divisor_degree (complex_ring,l) h (cd d) = &0 /\
                 f (right_coset
                     (free_abelian_group
                       {w | curve_place (complex_ring,l) h w})
                     (curve_principal_divisors (complex_ring,l) h INTER
                      {d | curve_divisor_degree (complex_ring,l) h d = &0})
                     d) =
                 right_coset
                  (free_abelian_group
                    {w | curve_place (complex_ring,l) h w})
                  (curve_principal_divisors (complex_ring,l) h INTER
                   {d | curve_divisor_degree (complex_ring,l) h d = &0})
                  (cd d) /\
                 RESTRICTION {j | j < n}
                  (\j. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                        n b p0 (cd d) j -
                       vsum {i | i < n}
                        (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                              n b p0 d i * sm i j)) IN
                 curve_period_lattice l h (tp,src,cmap,cinv) n b)
        ==> ?N:num->num->int.
              (!x j. x < 2 * n /\ j < n
                     ==> vsum {a | a < n} (\a. lb x a * sm a j) =
                         vsum {y | y < 2 * n}
                          (\y. Cx(real_of_int(N x y)) * lb y j)) /\
              (!r. f (ee r) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N x y))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let fl,t1 = CONJ_PAIR th in
  let l3,t2 = CONJ_PAIR t1 in
  let e1,t3 = CONJ_PAIR t2 in
  let e5,t4 = CONJ_PAIR t3 in
  let ha,hb = CONJ_PAIR t4 in
  let sgl = ISPECL
   [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`]
   CURVE_PERIOD_LATTICE_SUBGROUP in
  SUBGOAL_THEN
   `?N:num->num->int.
      !x j. x < 2 * n /\ j < n
            ==> vsum {a | a < n}
                 (\a. (lb:num->num->complex) x a *
                      (sm:num->num->complex) a j) =
                vsum {y | y < 2 * n}
                 (\y. Cx(real_of_int(N x y)) * lb y j)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:num` THEN
    ASM_CASES_TAC `x < 2 * n` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `RESTRICTION {i:num | i < n}
                  (\i. (lb:num->num->complex) x i)` ha) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[l3] THEN
      EXISTS_TAC `\k:num. if k = x then &1:int else &0` THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `vsum {k:num | k < 2 * n}
         (\k. (if k = x then Cx(&1) else Cx(&0)) *
              (lb:num->num->complex) k i)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th];
        MP_TAC(ISPECL
         [`{k:num | k < 2 * n}`; `\k:num. (lb:num->num->complex) k i`;
          `x:num`] VSUM_DELTA_COMPLEX_MUL) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    REWRITE_TAC[l3] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `m:num->int` THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num->num->int` THEN
  DISCH_THEN(fun hth ->
  REWRITE_TAC[hth] THEN X_GEN_TAC `r:num->real` THEN
  MP_TAC(SPEC `r:num->real` e1) THEN
  REWRITE_TAC[MATCH_MP CURVE_PIC0 fl; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` (fun both ->
  let dth,eq = CONJ_PAIR both in
  let b1 = MATCH_MP hb dth in
  let cdfa = CONJUNCT1 b1 and cddeg = CONJUNCT1(CONJUNCT2 b1)
  and fcl = CONJUNCT1(CONJUNCT2(CONJUNCT2 b1))
  and c2 = CONJUNCT2(CONJUNCT2(CONJUNCT2 b1)) in
  let c1 = EQ_MP (MATCH_MP (SPEC `r:num->real` e5) dth) (SYM eq) in
  let c3 = MATCH_MP ha c1 in
  SUBST1_TAC eq THEN REWRITE_TAC[fcl] THEN
  REWRITE_TAC[MATCH_MP
   (SPEC `\y:num. sum {x | x < 2 * n}
                   (\x. (r:num->real) x *
                        real_of_int ((N:num->num->int) x y))`
     e5) (CONJ cdfa cddeg)] THEN
  MP_TAC(MATCH_MP COMPLEX_PRODUCT_SUBGROUP_ADD (CONJ sgl (CONJ c2 c3))) THEN
  MATCH_MP_TAC(MESON[] `(a:num->complex) = b ==> a IN s ==> b IN s`) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `vsum {i | i < n}
     (\i. RESTRICTION {i | i < n}
           (\i. curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag) i -
                vsum {k | k < 2 * n}
                 (\k. Cx((r:num->real) k) * (lb:num->num->complex) k i)) i *
          (sm:num->num->complex) i j) =
    vsum {i | i < n}
     (\i. curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag) i * sm i j) -
    vsum {y | y < 2 * n}
     (\y. Cx(sum {x | x < 2 * n}
              (\x. r x * real_of_int ((N:num->num->int) x y))) *
          lb y j)`
  (fun key -> REWRITE_TAC[key] THEN MGL_SUMS_TAC THEN
              CONV_TAC COMPLEX_RING) THEN
  TRANS_TAC EQ_TRANS
   `vsum {i | i < n}
     (\i. curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag) i *
          (sm:num->num->complex) i j) -
    vsum {i | i < n}
     (\i. vsum {k | k < 2 * n}
           (\k. Cx((r:num->real) k) * (lb:num->num->complex) k i) *
          sm i j)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; COMPLEX_SUB_RDISTRIB];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {k | k < 2 * n}
     (\k. Cx((r:num->real) k) *
          vsum {i | i < n}
           (\i. (lb:num->num->complex) k i * (sm:num->num->complex) i j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {k | k < 2 * n}
     (\k. Cx((r:num->real) k) *
          vsum {y | y < 2 * n}
           (\y. Cx(real_of_int((N:num->num->int) k y)) *
                (lb:num->num->complex) y j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC hth THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {y | y < 2 * n}
     (\y. vsum {k | k < 2 * n}
           (\k. Cx((r:num->real) k) *
                Cx(real_of_int((N:num->num->int) k y))) *
          (lb:num->num->complex) y j)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
    REWRITE_TAC[FINITE_NUMSEG_LT];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; VSUM_CX]])))));;

(* ------------------------------------------------------------------------- *)
(* The class map of a correspondence (j1,j2) of function fields: with the  *)
(* hypotheses of CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX (sm the matrix  *)
(* of the correspondence on the regular differentials b) and those of        *)
(* CURVE_PIC0_CORRESPONDENCE it acts on the torus by an integer matrix N     *)
(* with lb x * sm = sum_y N x y * lb y.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_CORRESPONDENCE_INTEGER_MATRIX = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
    (j1:B->C) (j2:B->C) (n:num) (b:num->(B->B)->bool) (p0:B->bool)
    (sm:num->num->complex) (lb:num->num->complex)
    (ee:(num->real)->(B->bool)frag->bool).
        (field_extension (complex_ring,l) h /\
         transcendental_over (complex_ring,l) h x /\
         finite_extension
          (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
           l) I /\
         curve_over (complex_ring,l) h /\
         curve_complex_charts l h (tp,src,cmap,cinv) /\
         complex_manifold (tp,src,cmap,cinv) /\
         compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
         curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
         field_extension (complex_ring,l') (j1 o h) /\
         curve_over (complex_ring,l') (j1 o h) /\
         algebraic_extension (l,l') j1 /\ algebraic_extension (l,l') j2 /\
         (!c. c IN ring_carrier complex_ring ==> j2(h c) = j1(h c)) /\
         finite_extension (l,l') j2 /\
         (!i. i < n
              ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                /\
                  !w. curve_place (complex_ring,l) h w
                      ==> ?f. f IN w /\
                              b i = SND(kahler_module (complex_ring,l) h) f
                                     (kahler_d (complex_ring,l) h
                                       (curve_uniformizer l w))) /\
         (!j. j < n
              ==> curve_differential_trace (complex_ring,l,l') h j1
                   (kahler_lift (complex_ring,l) h
                     (FST(kahler_module (complex_ring,l') (j1 o h)),
                      \a y. SND(kahler_module (complex_ring,l') (j1 o h))
                             (j2 a) y)
                     (\f. kahler_d (complex_ring,l') (j1 o h) (j2 f))
                     (b j)) =
                  group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                   (\k. SND(kahler_module (complex_ring,l) h) (h(sm k j))
                         (b k))) /\
         curve_place (complex_ring,l) h p0) /\
        (finite_extension (l,l') j1 /\
         (!v. curve_place (complex_ring,l) h v
              ==> nsum {w | curve_place (complex_ring,l') (j1 o h) w /\
                            !x. x IN ring_carrier l
                                ==> (j1 x IN w <=> x IN v)}
                       (\w. ramification_index
                             (subring_generated l v,subring_generated l' w)
                             j1
                             {y | y IN w /\
                                  (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                            curve_place_degree (complex_ring,l') (j1 o h)
                             w) =
                  extension_degree (l,l') j1 *
                  curve_place_degree (complex_ring,l) h v) /\
         (!d. d IN curve_principal_divisors (complex_ring,l') (j2 o h)
              ==> curve_divisor_pushforward (l,l') j2 d IN
                  curve_principal_divisors (complex_ring,l) h)) /\
        (!u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b <=>
             ?m:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < 2 * n}
                            (\k. Cx(real_of_int(m k)) * lb k i))) /\
        (!r. ee r IN group_carrier (curve_pic0 (complex_ring,l) h)) /\
        (!r d. d IN group_carrier
                     (free_abelian_group
                     {w | curve_place (complex_ring,l) h w}) /\
               curve_divisor_degree (complex_ring,l) h d = &0
               ==> (right_coset
                    (free_abelian_group
                     {w | curve_place (complex_ring,l) h w})
                    (curve_principal_divisors (complex_ring,l) h INTER
                    {d | curve_divisor_degree (complex_ring,l) h d = &0})
                     d = ee r <=>
                    RESTRICTION {i | i < n}
                     (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                           n b p0 d i -
                          vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) IN
                    curve_period_lattice l h (tp,src,cmap,cinv) n b))
        ==> ?N:num->num->int.
              (!x j. x < 2 * n /\ j < n
                     ==> vsum {a | a < n} (\a. lb x a * sm a j) =
                         vsum {y | y < 2 * n}
                          (\y. Cx(real_of_int(N x y)) * lb y j)) /\
              (!r. right_coset
                    (free_abelian_group
                     {w | curve_place (complex_ring,l) h w})
                    (curve_principal_divisors (complex_ring,l) h INTER
                    {d | curve_divisor_degree (complex_ring,l) h d = &0})
                    (curve_divisor_pushforward (l,l') j2
                      (curve_divisor_pullback (complex_ring,l,l') h j1
                        (@d. d IN ee r))) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N x y))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let mh,t1 = CONJ_PAIR th in
  let ph,t2 = CONJ_PAIR t1 in
  let l3,t3 = CONJ_PAIR t2 in
  let e1,e5 = CONJ_PAIR t3 in
  let mc = CONJUNCTS mh in
  let fe = el 0 mc and algpsi = el 13 mc and ceq = el 14 mc in
  let finphi,pt = CONJ_PAIR ph in
  let ident,princ = CONJ_PAIR pt in
  let mat = MATCH_MP CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX mh in
  let ma,mb = CONJ_PAIR mat in
  let pic = MATCH_MP CURVE_PIC0_CORRESPONDENCE
   (end_itlist CONJ [fe; finphi; algpsi; ceq; ident; princ]) in
  let fl = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fe)) in
  let mem th =
    CONJUNCT1(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th) in
  let pullmem =
    mem(MATCH_MP CURVE_DIVISOR_PULLBACK_HOMOMORPHISM (CONJ fe finphi))
  and pushmem =
    mem(MATCH_MP CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM (CONJ fe algpsi)) in
  SUBGOAL_THEN `(j2:B->C) o (h:complex->B) = j1 o h` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN MATCH_MP_TAC ceq THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `p0:B->bool`; `lb:num->num->complex`;
    `ee:(num->real)->(B->bool)frag->bool`; `sm:num->num->complex`;
    `\c:(B->bool)frag->bool.
        right_coset
         (free_abelian_group
           {w | curve_place (complex_ring,l:B ring) (h:complex->B) w})
         (curve_principal_divisors (complex_ring,l) h INTER
          {d | curve_divisor_degree (complex_ring,l) h d = &0})
         (curve_divisor_pushforward (l,l':C ring) (j2:B->C)
           (curve_divisor_pullback (complex_ring,l,l') h (j1:B->C)
             (@d. d IN c)))`;
    `\d:(B->bool)frag.
        curve_divisor_pushforward (l:B ring,l':C ring) (j2:B->C)
         (curve_divisor_pullback (complex_ring,l,l') (h:complex->B)
           (j1:B->C) d)`]
   CURVE_PIC0_OPERATOR_INTEGER_MATRIX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC fl; ACCEPT_TAC l3; ACCEPT_TAC e1; ACCEPT_TAC e5;
    ACCEPT_TAC ma; ALL_TAC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(fun dth ->
  let dfa,ddeg = CONJ_PAIR dth in
  SUBGOAL_THEN
   `curve_divisor_pullback (complex_ring,l:B ring,l':C ring)
     (h:complex->B) (j1:B->C) (d:(B->bool)frag) IN
    group_carrier
     (free_abelian_group {w | curve_place (complex_ring,l') (j1 o h) w})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC pullmem THEN ACCEPT_TAC dfa; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC
     `curve_divisor_pullback (complex_ring,l:B ring,l':C ring)
       (h:complex->B) (j1:B->C) (d:(B->bool)frag)` pushmem) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`; `j2:B->C`;
      `curve_divisor_pullback (complex_ring,l:B ring,l':C ring)
        (h:complex->B) (j1:B->C) (d:(B->bool)frag)`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[fe; algpsi] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(MATCH_MP CURVE_DIVISOR_DEGREE_PULLBACK
     (end_itlist CONJ [fe; finphi; ident; dfa])) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ddeg; INT_MUL_RZERO];
    ACCEPT_TAC(BETA_RULE(MATCH_MP (CONJUNCT2 pic) dth));
    ACCEPT_TAC(MATCH_MP mb dth)])));;

the_interface := mg_lat_corr_saved_interface;;
type_invention_error := mg_lat_corr_saved_tie;;
