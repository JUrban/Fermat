(* ========================================================================= *)
(* Automorphisms of a complex curve and the diamond operators of X_1(M) on   *)
(* the real torus of the degree 0 divisor classes.                           *)
(*                                                                           *)
(* Over an algebraically closed field the pushforward of divisors along the  *)
(* identity is the identity (CURVE_DIVISOR_PUSHFORWARD_ID). An automorphism  *)
(* s of a complex function field l that fixes the constants acts on the      *)
(* divisor classes by IMAGE (frag_extend (frag_of o IMAGE s)); this is the   *)
(* class map of the correspondence (s,I), so with the matrix sm of that      *)
(* correspondence on a basis b of the regular differentials it acts on the   *)
(* torus by an integer matrix N with lb x * sm = sum_y N x y * lb y          *)
(* (CURVE_PIC0_AUTOMORPHISM_INTEGER_MATRIX). The diamond automorphisms of    *)
(* the function field of X_1(M) are such automorphisms                       *)
(* (X1_COMPLEX_DIAMOND_AUTOMORPHISM); hence the matrix of a diamond on the   *)
(* differentials (X1_COMPLEX_DIAMOND_DIFFERENTIAL_MATRIX) and the integer    *)
(* matrix of diamond_one_bar (X1_COMPLEX_DIAMOND_INTEGER_MATRIX).            *)
(* ========================================================================= *)

let mg_lat_diamond_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_hecke.ml";;
type_invention_error := true;;

let mg_lat_diamond_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgdm_lc",`:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The pushforward along the identity.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PUSHFORWARD_ID = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_divisor_pushforward (l,l) I d = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN STRIP_TAC THEN
  REWRITE_TAC[curve_divisor_pushforward] THEN
  GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `h:A->B`; `I:B->B`;
    `w:B->bool`] CURVE_RESIDUE_DEGREE_ONE_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ I x IN w} = (w:B->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; I_THM] THEN ASM SET_TAC[];
    CONV_TAC FRAG_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism s of a complex function field that fixes the constants:   *)
(* its action on the classes of degree 0 on the torus. The matrix sm is the  *)
(* one of the correspondence (s,I) on the regular differentials b.           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_AUTOMORPHISM_INTEGER_MATRIX = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (s:B->B) (n:num)
    (b:num->(B->B)->bool) (p0:B->bool) (sm:num->num->complex)
    (lb:num->num->complex) (ee:(num->real)->(B->bool)frag->bool).
        (field_extension (complex_ring,l) h /\
         transcendental_over (complex_ring,l) h x /\
         finite_extension
          (subfield_generated l
            (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
         curve_over (complex_ring,l) h /\
         curve_complex_charts l h (tp,src,cmap,cinv) /\
         complex_manifold (tp,src,cmap,cinv) /\
         compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
         curve_charts_meromorphic l h (tp,src,cmap,cinv)) /\
        (ring_automorphism l s /\ (!c. s (h c) = h c)) /\
        (!i. i < n
             ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             b i = SND(kahler_module (complex_ring,l) h) f
                                    (kahler_d (complex_ring,l) h
                                      (curve_uniformizer l w))) /\
        (!j. j < n
             ==> curve_differential_correspondence (complex_ring,l,l) h h
                  s I (b j) =
                 group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                  (\k. SND(kahler_module (complex_ring,l) h) (h (sm k j))
                        (b k))) /\
        curve_place (complex_ring,l) h p0 /\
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
              (!r. IMAGE (frag_extend (frag_of o IMAGE s)) (ee r) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N x y))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let base,t1 = CONJ_PAIR th in
  let aut,t2 = CONJ_PAIR t1 in
  let breg,t3 = CONJ_PAIR t2 in
  let tie0,t4 = CONJ_PAIR t3 in
  let pth,t5 = CONJ_PAIR t4 in
  let l3,t6 = CONJ_PAIR t5 in
  let e1,e5 = CONJ_PAIR t6 in
  let bc = CONJUNCTS base in
  let fe = el 0 bc and co = el 3 bc in
  let sa,sfix = CONJ_PAIR aut in
  let fl = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fe)) in
  let soh = TAC_PROOF
   (([],`(s:B->B) o (h:complex->B) = h`),
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM; sfix]) in
  let ff = DISJ1 fl `field (l:B ring)` in
  let fins = MATCH_MP FINITE_EXTENSION_ISOMORPHISM
   (CONJ ff (REWRITE_RULE[ring_automorphism] sa))
  and finI = MATCH_MP FINITE_EXTENSION_ISOMORPHISM
   (CONJ ff (ISPEC `l:B ring` RING_ISOMORPHISM_I)) in
  let algs = MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION fins
  and algI = MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION finI in
  let tie = REWRITE_RULE
   [curve_differential_correspondence; restrict_scalars] tie0 in
  let autI = ISPEC `complex_ring` RING_AUTOMORPHISM_I in
  let fixI = TAC_PROOF
   (([],`!c. c IN ring_carrier complex_ring ==> (s:B->B) (h c) = h (I c)`),
    REWRITE_TAC[I_THM; sfix])
  and fixc = TAC_PROOF
   (([],`!c. c IN ring_carrier complex_ring ==> (s:B->B) (h c) = h c`),
    REWRITE_TAC[sfix]) in
  MP_TAC(REWRITE_RULE[soh; ETA_AX] (ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `l:B ring`; `s:B->B`; `I:B->B`;
    `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `sm:num->num->complex`]
   CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[base; fe; co; algs; algI; finI; breg; tie; pth] THEN
    REWRITE_TAC[I_THM; sfix];
    ALL_TAC] THEN
  DISCH_THEN(fun mat ->
  let ma,mb = CONJ_PAIR mat in
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `p0:B->bool`; `lb:num->num->complex`;
    `ee:(num->real)->(B->bool)frag->bool`; `sm:num->num->complex`;
    `IMAGE (frag_extend (frag_of o IMAGE (s:B->B))):
     ((B->bool)frag->bool)->(B->bool)frag->bool`;
    `frag_extend (frag_of o IMAGE (s:B->B)):(B->bool)frag->(B->bool)frag`]
   CURVE_PIC0_OPERATOR_INTEGER_MATRIX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC fl; ACCEPT_TAC l3; ACCEPT_TAC e1; ACCEPT_TAC e5;
    ACCEPT_TAC ma; ALL_TAC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(fun dth ->
  let dfa,ddeg = CONJ_PAIR dth in
  let cdfa = MATCH_MP CURVE_DIVISOR_IMAGE
   (end_itlist CONJ [sa; autI; fixI; dfa]) in
  let cddeg = MATCH_MP CURVE_DIVISOR_DEGREE_IMAGE
   (end_itlist CONJ [fe; sa; autI; fixI; dfa]) in
  let cos = MATCH_MP CURVE_PIC0_IMAGE_COSET
   (end_itlist CONJ [fe; sa; autI; fixI; dfa; ddeg]) in
  let pb = MATCH_MP CURVE_DIVISOR_PULLBACK_AUTOMORPHISM
   (end_itlist CONJ [fe; sa; fixc; dfa]) in
  let pf = MATCH_MP CURVE_DIVISOR_PUSHFORWARD_ID
   (end_itlist CONJ
     [fe; ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; co; cdfa]) in
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC cdfa;
    REWRITE_TAC[cddeg; ddeg];
    ACCEPT_TAC cos;
    ACCEPT_TAC(REWRITE_RULE[pb; pf] (MATCH_MP mb dth))]))));;

(* ------------------------------------------------------------------------- *)
(* The correspondence (s,I) of an automorphism s that fixes the constants    *)
(* maps regular differentials to regular differentials.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_AUTOMORPHISM_DIFFERENTIAL_REGULAR = prove
 (`!(l:B ring) (h:complex->B) (x:B) (s:B->B) om.
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l
           (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
        curve_over (complex_ring,l) h /\
        ring_automorphism l s /\ (!c. s (h c) = h c) /\
        om IN
        {z | z IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
             !w. curve_place (complex_ring,l) h w
                 ==> ?f. f IN w /\
                         z = SND(kahler_module (complex_ring,l) h) f
                              (kahler_d (complex_ring,l) h
                                (curve_uniformizer l w))}
        ==> curve_differential_correspondence (complex_ring,l,l) h h s I om
            IN
            {z | z IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             z = SND(kahler_module (complex_ring,l) h) f
                                  (kahler_d (complex_ring,l) h
                                    (curve_uniformizer l w))}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_differential_correspondence; restrict_scalars] THEN
  DISCH_THEN(fun th ->
  let cs = CONJUNCTS th in
  let fe = el 0 cs and tr = el 1 cs and fin = el 2 cs and co = el 3 cs
  and sa = el 4 cs and sfix = el 5 cs and omr = el 6 cs in
  let fl = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fe)) in
  let soh = TAC_PROOF
   (([],`(s:B->B) o (h:complex->B) = h`),
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM; sfix]) in
  let ff = DISJ1 fl `field (l:B ring)` in
  let fins = MATCH_MP FINITE_EXTENSION_ISOMORPHISM
   (CONJ ff (REWRITE_RULE[ring_automorphism] sa))
  and finI = MATCH_MP FINITE_EXTENSION_ISOMORPHISM
   (CONJ ff (ISPEC `l:B ring` RING_ISOMORPHISM_I)) in
  let algs = MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION fins
  and algI = MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION finI in
  MP_TAC(REWRITE_RULE[soh; ETA_AX] (ISPECL
   [`complex_ring`; `l:B ring`; `l:B ring`; `h:complex->B`; `s:B->B`;
    `I:B->B`; `om:(B->B)->bool`] CURVE_CORRESPONDENCE_DIFF_REGULAR)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                RING_CHAR_COMPLEX_RING; fe; co; algs; algI; finI; omr] THEN
    REWRITE_TAC[I_THM; sfix] THEN EXISTS_TAC `x:B` THEN
    REWRITE_TAC[tr; fin];
    DISCH_THEN ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphisms of the function field of X_1(M) over the        *)
(* complex numbers are automorphisms that fix the constants.                 *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_DIAMOND_AUTOMORPHISM = prove
 (`!M d. ring_automorphism (x1_function_field_bar complex_ring Cx M)
          (diamond_aut_bar complex_ring Cx M d) /\
         (!c. diamond_aut_bar complex_ring Cx M d
               (laurent_const complex_ring c) =
              laurent_const complex_ring c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[diamond_aut_bar; base_change_aut; x1_function_field_bar] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
    REWRITE_TAC[IN_GALOIS_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[];
    REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The matrix of the diamond at d on a basis of the regular differentials.   *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_DIAMOND_DIFFERENTIAL_MATRIX = prove
 (`!M d n b.
        ~(M = 0) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n})
        ==> ?sm. !j. j < n
                     ==> curve_differential_correspondence
                          (complex_ring,
                           x1_function_field_bar complex_ring Cx M,
                           x1_function_field_bar complex_ring Cx M)
                          (laurent_const complex_ring)
                          (laurent_const complex_ring)
                          (diamond_aut_bar complex_ring Cx M d) I (b j) =
                         group_sum
                          (FST(kahler_module
                                (complex_ring,
                                 x1_function_field_bar complex_ring Cx M)
                                (laurent_const complex_ring)))
                          {k | k < n}
                          (\k. SND(kahler_module
                                    (complex_ring,
                                     x1_function_field_bar complex_ring Cx M)
                                    (laurent_const complex_ring))
                                 (laurent_const complex_ring (sm k j))
                                 (b k))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let mnz,bas0 = CONJ_PAIR th in
  let bas = REWRITE_RULE[curve_regular_differentials] bas0 in
  let st = MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz in
  let fe,s1 = CONJ_PAIR st in
  let ex,s2 = CONJ_PAIR s1 in
  let co = CONJUNCT1 s2 in
  let sa,sfix = CONJ_PAIR
   (SPECL [`M:num`; `d:num`] X1_COMPLEX_DIAMOND_AUTOMORPHISM) in
  X_CHOOSE_THEN `x:mgdm_lc` (fun xth ->
  let tr,fin = CONJ_PAIR xth in
  let be = MATCH_MP CURVE_REGULAR_DIFFERENTIALS_BASIS_ELEMENTS
   (end_itlist CONJ [fe; tr; fin; bas]) in
  let bf,br = CONJ_PAIR be in
  MATCH_MP_TAC CURVE_REGULAR_DIFFERENTIALS_MATRIX_EXISTS THEN
  REWRITE_TAC[fe; bas] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_AUTOMORPHISM_DIFFERENTIAL_REGULAR THEN
  EXISTS_TAC `x:mgdm_lc` THEN
  REWRITE_TAC[fe; tr; fin; co; sa; sfix; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun jn -> ACCEPT_TAC(CONJUNCT1(MATCH_MP bf jn)));
    X_GEN_TAC `w:mgdm_lc->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC br THEN ASM_REWRITE_TAC[]]) ex));;

(* ------------------------------------------------------------------------- *)
(* The diamond operator at q on the classes of X_1(M) over the complex       *)
(* numbers: with the matrix sm of the diamond on the basis b it acts on the  *)
(* torus by an integer matrix N with lb x * sm = sum_y N x y * lb y.         *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_DIAMOND_INTEGER_MATRIX = prove
 (`!M q n b tp src cmap cinv p0 (lb:num->num->complex) ee
    (sm:num->num->complex).
        ~(M = 0) /\
        (curve_complex_charts
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv) /\
         complex_manifold (tp,src,cmap,cinv) /\
         compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
         curve_charts_meromorphic
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv)) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n}) /\
        curve_place
         (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring) p0 /\
        (!j. j < n
             ==> curve_differential_correspondence
                  (complex_ring,
                   x1_function_field_bar complex_ring Cx M,
                   x1_function_field_bar complex_ring Cx M)
                  (laurent_const complex_ring)
                  (laurent_const complex_ring)
                  (diamond_aut_bar complex_ring Cx M q) I (b j) =
                 group_sum
                  (FST(kahler_module
                        (complex_ring,
                         x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)))
                  {k | k < n}
                  (\k. SND(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring))
                         (laurent_const complex_ring (sm k j))
                         (b k))) /\
        (!u. u IN curve_period_lattice
                   (x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring) (tp,src,cmap,cinv) n b <=>
             ?m:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < 2 * n}
                            (\k. Cx(real_of_int(m k)) * lb k i))) /\
        (!r. ee r IN
             group_carrier
              (curve_pic0
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) /\
        (!r d. d IN group_carrier
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w}) /\
               curve_divisor_degree
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring) d = &0
               ==> (right_coset
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w})
                     (curve_principal_divisors
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring) INTER
                      {d | curve_divisor_degree
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring) d = &0})
                     d = ee r <=>
                    RESTRICTION {i | i < n}
                     (\i. curve_abel_jacobi_div
                           (x1_function_field_bar complex_ring Cx M)
                           (laurent_const complex_ring)
                           (tp,src,cmap,cinv) n b p0 d i -
                          vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) IN
                    curve_period_lattice
                     (x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring) (tp,src,cmap,cinv) n b))
        ==> ?N:num->num->int.
              (!x j. x < 2 * n /\ j < n
                     ==> vsum {a | a < n} (\a. lb x a * sm a j) =
                         vsum {y | y < 2 * n}
                          (\y. Cx(real_of_int(N x y)) * lb y j)) /\
              (!r. diamond_one_bar complex_ring Cx M q (ee r) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N x y))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_one_bar] THEN
  DISCH_THEN(fun th ->
  let mnz,t1 = CONJ_PAIR th in
  let cth,t2 = CONJ_PAIR t1 in
  let bas0,t3 = CONJ_PAIR t2 in
  let pth,t4 = CONJ_PAIR t3 in
  let tie,t5 = CONJ_PAIR t4 in
  let l3,t6 = CONJ_PAIR t5 in
  let e1,e5 = CONJ_PAIR t6 in
  let bas = REWRITE_RULE[curve_regular_differentials] bas0 in
  let st = MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz in
  let fe,s1 = CONJ_PAIR st in
  let ex,s2 = CONJ_PAIR s1 in
  let co = CONJUNCT1 s2 in
  let sa,sfix = CONJ_PAIR
   (SPECL [`M:num`; `q:num`] X1_COMPLEX_DIAMOND_AUTOMORPHISM) in
  X_CHOOSE_THEN `x:mgdm_lc` (fun xth ->
  let be = MATCH_MP CURVE_REGULAR_DIFFERENTIALS_BASIS_ELEMENTS
   (end_itlist CONJ [fe; CONJUNCT1 xth; CONJUNCT2 xth; bas]) in
  let bf,br = CONJ_PAIR be in
  MP_TAC(ISPECL
   [`x1_function_field_bar complex_ring Cx M`;
    `laurent_const complex_ring`; `x:mgdm_lc`;
    `tp:(mgdm_lc->bool)topology`;
    `src:(mgdm_lc->bool)->(mgdm_lc->bool)->bool`;
    `cmap:(mgdm_lc->bool)->(mgdm_lc->bool)->complex`;
    `cinv:(mgdm_lc->bool)->complex->(mgdm_lc->bool)`;
    `diamond_aut_bar complex_ring Cx M q`; `n:num`;
    `b:num->(mgdm_lc->mgdm_lc)->bool`; `p0:mgdm_lc->bool`;
    `sm:num->num->complex`; `lb:num->num->complex`;
    `ee:(num->real)->(mgdm_lc->bool)frag->bool`]
   CURVE_PIC0_AUTOMORPHISM_INTEGER_MATRIX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[fe; xth; co; cth; sa; sfix; pth; tie; l3; e1; e5] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun jn -> ACCEPT_TAC(CONJUNCT1(MATCH_MP bf jn)));
      X_GEN_TAC `w:mgdm_lc->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC br THEN ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]) ex));;

remove_type_abbrev "mgdm_lc";;
the_interface := mg_lat_diamond_saved_interface;;
type_invention_error := mg_lat_diamond_saved_tie;;
