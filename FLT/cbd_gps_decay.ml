(* ========================================================================= *)
(* The decay of the kernel of a test function on Siegel sets                 *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(* Notation: k a number field, G = GL2 of the adeles of k, n(t) the          *)
(* unipotent matrix ring_mat2 1 t 0 1 of an adele t, z.y the product of the  *)
(* scalar matrix of an idele z with y, h = adelic_height k, K_f(x,y) =       *)
(* adelic_kernel k f x y (the sum of f(x^-1 q y) over q in GL2(k)), KER =    *)
(* cbd_kernel k nuz omega xc f (the integral over omega of xc z * K_f(x,     *)
(* z.y)), KERC = cbd_kernel_const k nuz omega xc f (the constant term of KER *)
(* in the FIRST variable), V = cbd_central_volume k nuz omega alpha beta.    *)
(*                                                                           *)
(* Main statements:                                                          *)
(*   GPS_HEIGHT_CUSP, GPS_HEIGHT_BOREL   if x^-1 q (z.y) lies in a compact   *)
(*       set and q in GL2(k) is not upper triangular, h(x) h(y) is bounded;  *)
(*       if x^-1 n(t) q (z.y) does and q is upper triangular, h(x) and h(y)  *)
(*       are comparable.                                                     *)
(*   GPS_DIAGONAL_COUNT   the number of diagonal d in GL2(k) with x^-1 n(t)  *)
(*       d y in a compact set for some adele t is bounded for ALL x, y.      *)
(*   GPS_CONV_CONSTANT_TERM   V * the constant term of conv_op k f v at x is *)
(*       the integral over s0 of KERC(x,y) * v y.                            *)
(*   GPS_KERNEL_ANN   KERC = 0 for an annihilated function; ANN_KILLS.       *)
(*   GPS_KERNEL_CUSPIDAL   V * conv_op k f v x is the integral of (KER -     *)
(*       KERC)(x,y) * v y for a cuspidal v.                                  *)
(*   GPS_KERNEL_DECAY (the key estimate)   KER - KERC decays rapidly in both *)
(*       heights on Siegel unions, for finite sums of factorizable test      *)
(*       functions.                                                          *)
(*   GPS_KERNEL_BAND_BOUND, GPS_KERNEL_L2_PROD   for an annihilated function *)
(*       KER is bounded on bands of the determinant and square integrable    *)
(*       on s0 x s0.                                                         *)
(*   GPS_KERNEL_ROW   the rows of the weighted kernel are continuous         *)
(*       members.                                                            *)
(*   GPS_SUP_CUSPIDAL, GPS_SUP_DOMAIN   sup bounds of conv_op k f v by the   *)
(*       L2 norm of a cuspidal v.                                            *)
(*   GPS_KERNEL_OP   the kernel identity for a cbd_test_fn.                  *)
(*                                                                           *)
(* Method. (1) Heights: three theorems of FLT/adelic_height*.ml and          *)
(* siegelsets.ml. (2) Counting: if q0 and q both have x^-1 q y in a compact  *)
(* set c then x^-1 (q q0^-1) x lies in c c^-1; for x in a compact set this   *)
(* leaves finitely many q q0^-1, uniformly in y; for diagonal d the trace    *)
(* and the determinant of d d0^-1 lie in compact sets of adeles, for all x.  *)
(* (3) KERC(x,y) is KER of the box average of f (cut off to G) at (1,y): so  *)
(* the statements of FLT/cbd_gps_kernel.ml on KER apply to it once the       *)
(* box average is shown to be continuous with compact support. (4) The sum   *)
(* over GL2(k) is regrouped along the unipotent group N(k) with reduced      *)
(* representatives; for an annihilated function the regrouped sum            *)
(* telescopes; high in the cusp only diagonal representatives remain and     *)
(* each inner sum minus its integral is the periodized slice                 *)
(* (GPS_SLICE_DECAY).                                                        *)
(*                                                                           *)
(* The statements on the kernel are theorems of FLT/cbd_gps_kernel.ml        *)
(* and FLT/cbd_gps_kernel_folded.ml, GPS_SLICE_DECAY is one of               *)
(* FLT/cbd_gps_slice.ml and STF_TEST_FN_CONTINUOUS_COMPACT one of            *)
(* FLT/cbd_stf_testfn.ml. The file uses ORB_DATA, ORB_VOLUME                 *)
(* (FLT/cbd_orb_characters.ml).                                              *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 134 of 139 theorems of this file are kept.    *)

let cbd_gps_decay_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/idelemaxcompact.ml";;
(* GPS_GLOBAL_POINTS_COMPACT_FINITE, GPS_IDELE_BAND_FINITE and the lemmas    *)
(* GPSK_GLOBAL_HOM, GPSK_COMPACT_IN_CARRIER.                                 *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
(* GPS_KERNEL_INTEGRABLE, GPS_KERNEL_VSUM, GPS_KERNEL_CONTINUOUS,            *)
(* GPS_KERNEL_EQUIVARIANT, GPS_KERNEL_CONV_OP (in the constants of           *)
(* FLT/cbd_defs.ml).                                                         *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* GPS_SLICE_DECAY (gp2).                                                    *)
type_invention_error := false;;
needs "FLT/cbd_gps_slice.ml";;
(* STF_TEST_FN_CONTINUOUS_COMPACT.                                           *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* ORB_DATA, ORB_VOLUME.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
type_invention_error := true;;

let cbd_gps_decay_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the adeles of a field k:A ring, abbreviated in this file.     *)

new_type_abbrev("gpsd_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An integral with a parameter: for a finite measure carried by a subset of *)
(* a compact set and a function that is continuous on the product, the       *)
(* integral over the first variable is continuous in the second (tube        *)
(* lemma).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_MEASURE_INTEGRAL_PARAMETER = prove
 (`!(topb:B topology) (top:A topology) (m:B measure_space) kc
    (fq:B#A->complex).
     compact_in topb kc /\ measure_carrier m SUBSET kc /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in topb u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (prod_topology topb top,euclidean) fq
     ==> continuous_map (top,euclidean)
           (\y. measure_integral m (\t. fq(t,y)))`,
  let hascross th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = "CROSS"))
        (concl th) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:A. y IN topspace top
          ==> continuous_map (topb,euclidean) (\t:B. (fq:B#A->complex)(t,y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\t:B. (fq:B#A->complex)(t,y)) = fq o (\t. t,y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (topb:B topology) (top:A topology)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                    CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN topspace top
          ==> measure_integrable m (\t:B. (fq:B#A->complex)(t,y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`topb:B topology`; `kc:B->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `mv = measure_value (m:B measure_space) (measure_carrier m)` THEN
  SUBGOAL_THEN `&0 <= mv` ASSUME_TAC THENL
   [EXPAND_TAC "mv" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < mv + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_TO_METRIC; MBALL_EUCLIDEAN; IN_BALL] THEN
  X_GEN_TAC `y0:A` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`topb:B topology`; `top:A topology`; `kc:B->bool`; `y0:A`;
    `{z:B#A | z IN topspace(prod_topology (topb:B topology)
                                          (top:A topology)) /\
              (fq:B#A->complex) z - fq(FST z,y0) IN
              ball(vec 0,r / (&2 * (mv + &1)))}`]
   TUBE_LEMMA_LEFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:(real^2)topology` THEN
      REWRITE_TAC[OPEN_IN_EUCLIDEAN; OPEN_BALL] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      SUBGOAL_THEN
       `(\z:B#A. (fq:B#A->complex)(FST z,y0)) = fq o (\z. FST z,y0)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (topb:B topology) (top:A topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST] THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                  TOPSPACE_PROD_TOPOLOGY; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `b:A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[VECTOR_SUB_REFL; IN_BALL_0; NORM_0] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->bool` (X_CHOOSE_THEN `v:A->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A) IN topspace top` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\t:B. (fq:B#A->complex)(t,y0)`;
                 `\t:B. (fq:B#A->complex)(t,y)`] MEASURE_INTEGRAL_SUB) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN SUBST1_TAC(SYM(CONJUNCT2 th))) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC
   `&2 * (r / (&2 * (mv + &1))) *
    measure_value (m:B measure_space) (measure_carrier m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_NORM_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(t:B,y:A)` o
      GEN_REWRITE_RULE I [SUBSET] o check hascross) THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; IN_BALL_0; FST; SND] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MESON_TAC[NORM_SUB; REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&2 * (r / (&2 * (mv + &1))) * mv = (r * mv) / (mv + &1)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < mv + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Regrouping a finite sum along a free action with a reduction map: if      *)
(* every q in gam is nu b (rho q) for some b in kk, rho is invariant under   *)
(* the action and the action is free, the sum of t over its support in gam   *)
(* is the sum over the reduced elements r of the sums of t(nu b r) over b.   *)
(* ------------------------------------------------------------------------- *)

let VSUM_REGROUP_BY_REDUCTION = prove
 (`!(nu:B->C->C) (rho:C->C) (gam:C->bool) (kc:B->bool) (t:C->real^N).
     (!q. q IN gam ==> rho q IN gam /\ ?b. b IN kc /\ q = nu b (rho q)) /\
     (!q b. q IN gam /\ b IN kc
            ==> nu b q IN gam /\ rho(nu b q) = rho q) /\
     (!q b b'. q IN gam /\ b IN kc /\ b' IN kc /\ nu b q = nu b' q
               ==> b = b') /\
     FINITE {q | q IN gam /\ ~(t q = vec 0)}
     ==> (!r. r IN gam ==> FINITE {b | b IN kc /\ ~(t(nu b r) = vec 0)}) /\
         vsum {q | q IN gam /\ ~(t q = vec 0)} t =
         vsum (IMAGE rho {q | q IN gam /\ ~(t q = vec 0)})
              (\r. vsum {b | b IN kc /\ ~(t(nu b r) = vec 0)}
                        (\b. t(nu b r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q:C. q IN gam ==> (rho:C->C)(rho q) = rho q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `r:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\b:B. (nu:B->C->C) b r`;
      `{q:C | q IN gam /\ ~((t:C->real^N) q = vec 0)}`; `kc:B->bool`]
     FINITE_IMAGE_INJ_GENERAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`rho:C->C`; `t:C->real^N`;
    `{q:C | q IN gam /\ ~((t:C->real^N) q = vec 0)}`] VSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `q0:C` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:C | (x IN gam /\ ~((t:C->real^N) x = vec 0)) /\
           (rho:C->C) x = rho q0} =
    IMAGE (\b:B. (nu:B->C->C) b (rho q0))
          {b | b IN kc /\ ~(t(nu b (rho q0)) = vec 0)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
       `?b:B. b IN kc /\ (x:C) = (nu:B->C->C) b ((rho:C->C) x)`
      MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B` THEN
      ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* Fubini for a parametrized translate: the integral over a group of ph      *)
(* times the average over b of f(x^-1 (u b)^-1 z) is the average over b of   *)
(* the integrals of ph(u b y) * f(x^-1 y). The proof is that of              *)
(* GROUP_HAAR_INTEGRAL_MUL_PARAMETRIC_TRANSLATE_ZERO of FLT/cuspunfold       *)
(* .ml (its special case with all averages of ph equal to 0), with the last  *)
(* step changed.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HAAR_INTEGRAL_MUL_PARAMETRIC_TRANSLATE = prove
 (`!(G:A group) (top:A topology) (mG:A measure_space) (topB:B topology)
    (mB:B measure_space) (u:B->A) (kb:A->bool) (ph:A->complex)
    (f:A->complex) (x:A).
     haar_measure G top mG /\ second_countable top /\
     second_countable topB /\ measure_carrier mB = topspace topB /\
     (!v. open_in topB v ==> v IN measure_sets mB) /\
     measure_carrier mB IN measure_finite mB /\
     continuous_map (topB,top) u /\
     compact_in top kb /\ (!b. b IN topspace topB ==> u b IN kb) /\
     (!c. compact_in top c
          ==> measure_integrable (restrict_measure mG c) ph) /\
     continuous_map (top,euclidean) f /\
     compact_in top
       (top closure_of {g1 | g1 IN group_carrier G /\ ~(f g1 = Cx(&0))}) /\
     x IN group_carrier G
     ==> measure_integrable mG
           (\z. ph z * measure_integral mB
                  (\b. f(group_mul G (group_inv G x)
                          (group_mul G (group_inv G (u b)) z)))) /\
         measure_integral mG
           (\z. ph z * measure_integral mB
                  (\b. f(group_mul G (group_inv G x)
                          (group_mul G (group_inv G (u b)) z)))) =
         measure_integral mB
           (\b. measure_integral mG
                  (\y. ph(group_mul G (u b) y) *
                       f(group_mul G (group_inv G x) y)))`,
  let lc = prove
   (`!G a w:A. a IN group_carrier G /\ w IN group_carrier G
               ==> group_mul G a (group_mul G (group_inv G a) w) = w /\
                   group_mul G (group_inv G a) (group_mul G a w) = w`,
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LINV; GROUP_MUL_LID;
             GROUP_INV]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  ABBREV_TAC `scl = (top:A topology) closure_of
                    {g1 | g1 IN group_carrier G /\ ~((f:A->complex) g1 =
                        Cx(&0))}` THEN
  SUBGOAL_THEN `scl SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [EXPAND_TAC "scl" THEN ASM_SMT_TAC[CLOSURE_OF_SUBSET_TOPSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g1:A. g1 IN group_carrier G /\ ~(f g1 = Cx(&0)) ==> g1 IN scl`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "scl" THEN
    MP_TAC(ISPECL [`top:A topology`;
      `{g1 | g1 IN group_carrier G /\ ~((f:A->complex) g1 = Cx(&0))}`]
      CLOSURE_OF_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `R = IMAGE (\p:A#A. group_mul G (FST p) (group_mul G (x:A) (SND
      p)))
                        (kb CROSS scl)` THEN
  SUBGOAL_THEN `compact_in (top:A topology) R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `R SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `R IN measure_sets (mG:A measure_space)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN]; ALL_TAC] THEN
  ABBREV_TAC `phR = \z:A. if z IN R then (ph:A->complex) z else Cx(&0)` THEN
  SUBGOAL_THEN `measure_integrable (mG:A measure_space) (phR:A->complex)`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mG:A measure_space`; `R:A->bool`; `ph:A->complex`]
      MEASURE_INTEGRAL_RESTRICT_MEASURE_IF) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0] THEN EXPAND_TAC "phR" THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Th = \p:B#A. (phR:A->complex)(SND p) *
     f(group_mul G (group_inv G (x:A))
        (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p)))` THEN
  SUBGOAL_THEN
   `!b z. b IN topspace topB /\ z IN group_carrier G
          ==> (Th:B#A->complex)(b,z) =
              ph z * f(group_mul G (group_inv G (x:A))
                        (group_mul G (group_inv G ((u:B->A) b)) z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Th" THEN EXPAND_TAC "phR" THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B->A) b IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    ASM_CASES_TAC
     `(f:A->complex)(group_mul G (group_inv G (x:A))
        (group_mul G (group_inv G ((u:B->A) b)) z)) = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `(z:A) IN R` (fun th -> ASM_SMT_TAC[th]) THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC
     [`(u:B->A) b`;
      `group_mul G (group_inv G (x:A)) (group_mul G (group_inv G ((u:B->A) b))
          z)`] THEN
    ASM_SIMP_TAC[lc; GROUP_INV; GROUP_MUL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (mG:A measure_space)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (mB:B measure_space)` ASSUME_TAC THENL
   [REWRITE_TAC[sigma_finite_measure] THEN
    EXISTS_TAC `{measure_carrier (mB:B measure_space)}` THEN
    ASM_REWRITE_TAC[COUNTABLE_SING; UNIONS_1; SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. b IN topspace topB ==> (u:B->A) b IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `!v. open_in top v ==> v IN measure_sets (mG:A measure_space)`
  ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?cu. &0 < cu /\
         !g1:A. g1 IN group_carrier G ==> norm((f:A->complex) g1) <= cu`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `compact_in euclidean (IMAGE (f:A->complex) scl)` MP_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `cu:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cu:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `g1:A` THEN
    DISCH_TAC THEN ASM_CASES_TAC `(f:A->complex) g1 = Cx(&0)` THEN
    ASM_SMT_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology (topB:B topology) (top:A topology),top)
      (\p. group_mul G (group_inv G (x:A))
             (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\p:B#A. (u:B->A)(FST p)) = u o FST` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `topB:B topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (mB:B measure_space) (mG:A measure_space))
      (\p. (f:A->complex)(group_mul G (group_inv G (x:A))
             (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    MAP_EVERY EXISTS_TAC [`topB:B topology`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\p. (f:A->complex)(group_mul G (group_inv G (x:A))
             (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p)))) =
      f o (\p. group_mul G (group_inv G x)
             (group_mul G (group_inv G (u(FST p))) (SND p)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (mB:B measure_space) (mG:A measure_space))
      (\p. (phR:A->complex)(SND p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mB:B measure_space`; `mG:A measure_space`;
      `\b:B. Cx(&0)`; `phR:A->complex`] MEASURE_MEASURABLE_PROD_FST_SND) THEN
    ASM_SIMP_TAC[MEASURE_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (mB:B measure_space) (mG:A measure_space))
      (Th:B#A->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Th" THEN
    MATCH_MP_TAC(GEN_ALL(CONJUNCT1(SPEC_ALL
        MEASURE_MEASURABLE_COMPLEX_MUL_CNJ)))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (mG:A measure_space)
      (\z. cu * norm((phR:A->complex) z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mG:A measure_space`; `\z. norm((phR:A->complex) z)`;
      `cu:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable
      (prod_measure (mB:B measure_space) (mG:A measure_space))
      (\p. cu * norm((phR:A->complex)(SND p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI_SWAP THEN ASM_REWRITE_TAC[SND] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\p:B#A. cu * norm((phR:A->complex)(SND p))) =
        (\y:complex. cu % lift(norm y)) o (\p. phR(SND p))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_CMUL THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID];
      ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST];
      SUBGOAL_THEN
       `!c. measure_real_integrable (mG:A measure_space)
              (\y. (cu * norm((phR:A->complex) y)) * c)`
      ASSUME_TAC THENL
       [GEN_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
        MP_TAC(ISPECL [`mG:A measure_space`;
          `\z. cu * norm((phR:A->complex) z)`; `c:real`]
          MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable
      (prod_measure (mB:B measure_space) (mG:A measure_space))
      (Th:B#A->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC `\p:B#A. cu * norm((phR:A->complex)(SND p))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\p. norm((Th:B#A->complex) p)) =
        (\y:complex. lift(norm y)) o Th`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`b:B`; `z:A`] THEN STRIP_TAC THEN
    EXPAND_TAC "Th" THEN REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_MUL; SND; FST]
        THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `(u:B->A) b IN group_carrier G /\ (z:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mB:B measure_space`; `mG:A measure_space`;
    `Th:B#A->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> measure_integral mB (\b. (Th:B#A->complex)(b,z)) =
            ph z * measure_integral mB
              (\b. f(group_mul G (group_inv G (x:A))
                      (group_mul G (group_inv G ((u:B->A) b)) z)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]
       THEN
    MP_TAC(ISPECL [`mB:B measure_space`; `\b. (Th:B#A->complex)(b,z)`;
      `\b. (ph:A->complex) z * f(group_mul G (group_inv G (x:A))
                      (group_mul G (group_inv G ((u:B->A) b)) z))`]
      MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mG:A measure_space`;
    `\y. measure_integral mB (\b. (Th:B#A->complex)(b,y))`;
    `\z. (ph:A->complex) z * measure_integral mB
              (\b. f(group_mul G (group_inv G (x:A))
                      (group_mul G (group_inv G ((u:B->A) b)) z)))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `pushforward_measure (\p:B#A. FST p,group_mul G ((u:B->A)(FST p)) (SND p))
      (measure_carrier mB CROSS group_carrier G) (prod_measure mB mG) =
    prod_measure (mB:B measure_space) (mG:A measure_space)`
  (LABEL_TAC "sh") THENL
   [MATCH_MP_TAC PROD_MEASURE_SHEAR THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mG:A measure_space`;
        `topB:B topology`; `mB:B measure_space`; `u:B->A`]
        HAAR_PROD_MEASURE_SHEAR_SETS) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mG:A measure_space`;
        `topB:B topology`; `mB:B measure_space`;
        `\b:B. group_inv G ((u:B->A) b)`] HAAR_PROD_MEASURE_SHEAR_SETS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "sh" (fun sh -> MP_TAC(REWRITE_RULE[sh] (ISPECL
    [`\p:B#A. FST p,group_mul G ((u:B->A)(FST p)) (SND p)`;
     `measure_carrier (mB:B measure_space) CROSS group_carrier (G:A group)`;
     `prod_measure (mB:B measure_space) (mG:A measure_space)`;
     `Th:B#A->complex`] MEASURE_INTEGRAL_PUSHFORWARD))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`b:B`; `z:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`mB:B measure_space`; `mG:A measure_space`;
    `(Th:B#A->complex) o
     (\p:B#A. FST p,group_mul G ((u:B->A)(FST p)) (SND p))`]
    PROD_FUBINI_VECTOR) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM; FST; SND] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `measure_integral mB
     (\b:B. measure_integral mG
       (\y:A. (Th:B#A->complex)(b,group_mul G ((u:B->A) b) y)))` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:C->real^N) = measure_integral m g1`) THEN
  X_GEN_TAC `b:B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:C->real^N) = measure_integral m g1`) THEN
  X_GEN_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:B->A) b IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "Th" THEN EXPAND_TAC "phR" THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[lc; GROUP_INV; GROUP_MUL] THEN
  ASM_CASES_TAC `(f:A->complex)(group_mul G (group_inv G (x:A)) y) = Cx(&0)`
  THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN `group_mul G ((u:B->A) b) y IN R` (fun th ->
    REWRITE_TAC[th]) THEN
  EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC
   [`(u:B->A) b`; `group_mul G (group_inv G (x:A)) y`] THEN
  ASM_SIMP_TAC[lc; GROUP_INV; GROUP_MUL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure restricted to a compact set (the local lemma rk of         *)
(* CONTINUOUS_MAP_RIGHT_CONVOLUTION, FLT/automorphic.ml, as a theorem);      *)
(* continuous functions are integrable on compact sets.                      *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_RESTRICT_COMPACT = prove
 (`!G top (m:A measure_space) k.
        haar_measure G top m /\ compact_in top k
        ==> k IN measure_sets m /\
            measure_carrier(restrict_measure m k) = k /\
            measure_carrier(restrict_measure m k) IN
              measure_finite(restrict_measure m k) /\
            (!u. open_in top u
                 ==> {x | x IN measure_carrier(restrict_measure m k) /\
                          x IN u} IN measure_sets(restrict_measure m k))`,
  REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `borel_in (top:A topology) k` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INTER; INTER_SUBSET] THEN
  ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN]);;

let HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT = prove
 (`!G top (m:A measure_space) (ph:A->complex) c.
        haar_measure G top m /\ continuous_map (top,euclidean) ph /\
        compact_in top c
        ==> measure_integrable (restrict_measure m c) ph`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `c:A->bool`] HAAR_MEASURE_RESTRICT_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`top:A topology`; `c:A->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* A subset of a group all of whose quotients x y^-1 lie in a finite set is  *)
(* finite, with at most as many elements.                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUBSET_FINITE_QUOTIENTS = prove
 (`!(G:A group) s fq.
     FINITE fq /\ s SUBSET group_carrier G /\
     (!x y. x IN s /\ y IN s ==> group_mul G x (group_inv G y) IN fq)
     ==> FINITE s /\ CARD s <= CARD fq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [ASM_REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `y:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `s SUBSET IMAGE (\e:A. group_mul G e y) fq` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `group_mul G x (group_inv G y):A` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\e:A. group_mul G e y) fq` THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    TRANS_TAC LE_TRANS `CARD(IMAGE (\e:A. group_mul G e y) fq)` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_IMAGE]]);;
(* ------------------------------------------------------------------------- *)
(* GL2 over a ring as a group: the matrix product and inverse are the group  *)
(* operations, so identities between products are proved by GROUP_TAC.       *)
(* ------------------------------------------------------------------------- *)

let GPSD_GLMUL = prove
 (`!r:A ring.
     ring_matrix_mul r = group_mul(general_linear_group r:(A^2^2)group)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let GPSD_GLINV = prove
 (`!r:A ring.
     ring_matrix_inv r = group_inv(general_linear_group r:(A^2^2)group)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let GPSD_GL_CLOSED = prove
 (`!(r:A ring) (x:A^2^2) y.
     x IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r) /\
         group_inv (general_linear_group r) x IN
         group_carrier(general_linear_group r)`,
  REWRITE_TAC[GPSD_GLMUL] THEN SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let GPSD_GL_CANCEL = prove
 (`!(r:A ring) (x:A^2^2) a w.
     x IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     w IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r x
           (ring_matrix_mul r
             (ring_matrix_mul r (group_inv (general_linear_group r) x) a)
             w) =
         ring_matrix_mul r a w`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

let GPSD_GL_CANCEL2 = prove
 (`!(r:A ring) (x:A^2^2) n a w.
     x IN group_carrier(general_linear_group r) /\
     n IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     w IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r x
           (ring_matrix_mul r
             (ring_matrix_mul r (group_inv (general_linear_group r) x)
                (ring_matrix_mul r n a))
             w) =
         ring_matrix_mul r n (ring_matrix_mul r a w)`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles of a number field: a topological group; the images of   *)
(* the rational points, the scalar matrices of ideles and the unipotent      *)
(* matrices of adeles belong to it.                                          *)
(* ------------------------------------------------------------------------- *)

let GPSD_TOPGROUP = prove
 (`!k:A ring.
     number_field k
     ==> topological_group
          (general_linear_group(adele_ring k):(gpsd_adele^2^2)group)
          (general_linear_topology (adele_ring k) (adele_topology k))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[]);;

let GPSD_GL2_MEMBERS = prove
 (`!k:A ring.
     number_field k
     ==> (!q:A^2^2.
            q IN group_carrier(general_linear_group k)
            ==> ring_matrix_map (adele_map k) q IN
                group_carrier(general_linear_group(adele_ring k))) /\
         (!z:gpsd_adele.
            ring_unit (adele_ring k) z
            ==> ring_matrix_scalar (adele_ring k) z IN
                group_carrier(general_linear_group(adele_ring k)
                               :(gpsd_adele^2^2)group)) /\
         (!t:gpsd_adele.
            t IN ring_carrier(adele_ring k)
            ==> ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                          (ring_1(adele_ring k)) IN
                group_carrier(general_linear_group(adele_ring k)))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GPSK_GLOBAL_HOM) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
             RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* Heights. The forms with a general second point w are the ones used below; *)
(* the interface forms have w = z.y.                                         *)
(* ------------------------------------------------------------------------- *)

let GPSD_REAL_CUSP = prove
 (`!kap a b c:real.
     &0 < kap /\ &0 <= b /\ kap * a <= c /\ c * b <= &1
     ==> a * b <= inv kap`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * b:real` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a * b) * kap = (kap * a) * b:real` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

let GPSD_HEIGHT_CUSP = prove
 (`!(k:A ring) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?kap. &0 < kap /\
               !x w (q:A^2^2).
                  x IN group_carrier(general_linear_group(adele_ring k)) /\
                  w IN group_carrier(general_linear_group(adele_ring k)) /\
                  q IN group_carrier(general_linear_group k) /\
                  ~(q$2$1 = ring_0 k) /\
                  ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_matrix_map (adele_map k) q)) w IN c
                  ==> adelic_height k x * adelic_height k w <= inv kap`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:gpsd_adele^2^2->bool`]
    ADELIC_HEIGHT_MUL_COMPACT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kappa:real` (X_CHOOSE_THEN `bv:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "bnd"))))) THEN
  EXISTS_TAC `kappa:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`x:gpsd_adele^2^2`; `w:gpsd_adele^2^2`; `q:A^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GPSD_GL2_MEMBERS]; ALL_TAC] THEN
  REMOVE_THEN "bnd" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_map (adele_map k) (q:A^2^2))) (w:gpsd_adele^2^2)`]) THEN
  ASM_SIMP_TAC[GPSD_GL_CANCEL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`; `w:gpsd_adele^2^2`]
    ADELIC_HEIGHT_GLOBAL_POINTS_MUL_MUL_LE_1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:gpsd_adele^2^2`] ADELIC_HEIGHT_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC GPSD_REAL_CUSP THEN
  EXISTS_TAC
   `adelic_height (k:A ring)
     (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (q:A^2^2))
       (w:gpsd_adele^2^2))` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let GPSD_HEIGHT_BOREL = prove
 (`!(k:A ring) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?kap bd.
           &0 < kap /\ &0 < bd /\
           !x w (q:A^2^2) t.
              x IN group_carrier(general_linear_group(adele_ring k)) /\
              w IN group_carrier(general_linear_group(adele_ring k)) /\
              q IN group_carrier(general_linear_group k) /\
              q$2$1 = ring_0 k /\ t IN ring_carrier(adele_ring k) /\
              ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (group_inv (general_linear_group(adele_ring k)) x)
                  (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) t
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_matrix_map (adele_map k) q))) w IN c
              ==> kap * adelic_height k x <= adelic_height k w /\
                  adelic_height k w <= bd * adelic_height k x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:gpsd_adele^2^2->bool`]
    ADELIC_HEIGHT_MUL_COMPACT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `kappa:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bv:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "bnd"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`x:gpsd_adele^2^2`; `w:gpsd_adele^2^2`; `q:A^2^2`; `t:gpsd_adele`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ADELIC_HEIGHT_UNIPOTENT_CENTRAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map (k:A ring))
      (q:A^2^2)) (w:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_CLOSED]; ALL_TAC] THEN
  REMOVE_THEN "bnd" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_mul (adele_ring k)
          (ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele)
             (ring_0(adele_ring k)) (ring_1(adele_ring k)))
          (ring_matrix_map (adele_map k) (q:A^2^2))))
      (w:gpsd_adele^2^2)`]) THEN
  ASM_SIMP_TAC[GPSD_GL_CANCEL2] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`; `w:gpsd_adele^2^2`]
    ADELIC_HEIGHT_GLOBAL_POINTS_MUL_BOREL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Counting: rational points and compact sets.                               *)
(* ------------------------------------------------------------------------- *)

let GPSD_IMG_MUL = prove
 (`!k:A ring.
     number_field k
     ==> (!a b:A^2^2.
            a IN group_carrier(general_linear_group k) /\
            b IN group_carrier(general_linear_group k)
            ==> ring_matrix_map (adele_map k)
                  (group_mul (general_linear_group k) a b) =
                group_mul (general_linear_group(adele_ring k))
                  (ring_matrix_map (adele_map k) a)
                  (ring_matrix_map (adele_map k) b)) /\
         (!a:A^2^2.
            a IN group_carrier(general_linear_group k)
            ==> ring_matrix_map (adele_map k)
                  (group_inv (general_linear_group k) a) =
                group_inv (general_linear_group(adele_ring k))
                  (ring_matrix_map (adele_map k) a))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP GPSK_GLOBAL_HOM) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism] THEN MESON_TAC[]);;

let GPSD_COMPACT_QUOTIENT = prove
 (`!(k:A ring) (c1:gpsd_adele^2^2->bool) c2.
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
       c1 /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
       c2
     ==> compact_in
          (general_linear_topology (adele_ring k) (adele_topology k))
          {u | ?a b. a IN c1 /\ b IN c2 /\
                     u = ring_matrix_mul (adele_ring k) a
                           (group_inv (general_linear_group(adele_ring k))
                              b)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GPSD_TOPGROUP) THEN
  SUBGOAL_THEN
   `{u | ?a b. a IN c1 /\ b IN c2 /\
               u = ring_matrix_mul (adele_ring (k:A ring)) a
                     (group_inv (general_linear_group(adele_ring k)) b)} =
    IMAGE (\p:(gpsd_adele^2^2)#(gpsd_adele^2^2).
             group_mul (general_linear_group(adele_ring k)) (FST p)
               (group_inv (general_linear_group(adele_ring k)) (SND p)))
          (c1 CROSS c2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                GPSD_GLMUL] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `prod_topology
    (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsd_adele^2^2)topology)
    (general_linear_topology (adele_ring k) (adele_topology k)
      :(gpsd_adele^2^2)topology)` THEN
  ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_SND]);;

let GPSD_GL_QUOTIENT = prove
 (`!(r:A ring) (x:A^2^2) a b w.
     x IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     b IN group_carrier(general_linear_group r) /\
     w IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (ring_matrix_mul r (group_inv (general_linear_group r) x)
              (group_mul (general_linear_group r) a
                 (group_inv (general_linear_group r) b))) x =
         ring_matrix_mul r
           (ring_matrix_mul r
              (ring_matrix_mul r (group_inv (general_linear_group r) x) a)
              w)
           (group_inv (general_linear_group r)
             (ring_matrix_mul r
               (ring_matrix_mul r (group_inv (general_linear_group r) x) b)
               w))`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

(* For x in a compact set and ANY w the number of rational q with x^-1 q w   *)
(* in a compact set c is bounded: the quotients q q0^-1 are conjugated by x  *)
(* into c c^-1.                                                              *)

let GPSD_COUNT_COMPACT = prove
 (`!(k:A ring) (c1:gpsd_adele^2^2->bool) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
       c1 /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?n. !x w.
           x IN c1 /\ w IN group_carrier(general_linear_group(adele_ring k))
           ==> FINITE {q:A^2^2 |
                  q IN group_carrier(general_linear_group k) /\
                  ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_matrix_map (adele_map k) q)) w IN c} /\
               CARD {q:A^2^2 |
                  q IN group_carrier(general_linear_group k) /\
                  ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_matrix_map (adele_map k) q)) w IN c} <= n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:gpsd_adele^2^2->bool`;
                 `c:gpsd_adele^2^2->bool`] GPSD_COMPACT_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c1:gpsd_adele^2^2->bool`; `c1:gpsd_adele^2^2->bool`;
    `{u:gpsd_adele^2^2 |
        ?a b. a IN c /\ b IN c /\
              u = ring_matrix_mul (adele_ring (k:A ring)) a
                    (group_inv (general_linear_group(adele_ring k)) b)}`]
    GPS_GLOBAL_POINTS_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    EXISTS_TAC (mk_comb(`CARD:((A^2^2)->bool)->num`,rand(concl th)))) THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `w:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GPSK_COMPACT_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUBSET_FINITE_QUOTIENTS THEN
  EXISTS_TAC `general_linear_group (k:A ring):(A^2^2)group` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:A^2^2`; `q0:A^2^2`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MAP_EVERY EXISTS_TAC [`x:gpsd_adele^2^2`; `x:gpsd_adele^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_map (adele_map k) (q:A^2^2))) (w:gpsd_adele^2^2)`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_map (adele_map k) (q0:A^2^2))) (w:gpsd_adele^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GPSD_IMG_MUL; GROUP_INV] THEN
  MATCH_MP_TAC GPSD_GL_QUOTIENT THEN
  ASM_SMT_TAC[GPSD_GL2_MEMBERS]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices: triangular shape, entries, trace and determinant of a     *)
(* conjugate and of an upper triangular matrix.                              *)
(* ------------------------------------------------------------------------- *)

let GPSD_UPPER_LOWER_2 = prove
 (`!(r:A ring) (m:A^2^2).
     (ring_matrix_upper r m <=> m$2$1 = ring_0 r) /\
     (ring_matrix_lower r m <=> m$1$2 = ring_0 r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix_upper; ring_matrix_lower; DIMINDEX_2] THEN
  CONJ_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`2`; `1`]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 2 /\ j = 1` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPECL [`1`; `2`]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 1 /\ j = 2` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC]);;

let GPSD_ENTRIES_2 = prove
 (`!(r:A ring) (m:A^2^2).
     ring_matrix r m <=>
     m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
     m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAT2]);;

let GPSD_CONJ_TRACE_DET = prove
 (`!(r:A ring) (x:A^2^2) u.
     x IN group_carrier(general_linear_group r) /\
     u IN group_carrier(general_linear_group r)
     ==> ring_matrix_trace r
           (ring_matrix_mul r (group_inv (general_linear_group r) x)
              (ring_matrix_mul r u x)) = ring_matrix_trace r u /\
         ring_matrix_det r
           (ring_matrix_mul r (group_inv (general_linear_group r) x)
              (ring_matrix_mul r u x)) = ring_matrix_det r u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group r) (x:A^2^2) IN
    group_carrier(general_linear_group r)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  UNDISCH_TAC `(u:A^2^2) IN group_carrier(general_linear_group r)` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `group_inv (general_linear_group r) (x:A^2^2)`;
                 `u:A^2^2`] RING_MATRIX_TRACE_CONJUGATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `group_inv (general_linear_group r) (x:A^2^2)`;
                 `u:A^2^2`] RING_MATRIX_DET_CONJUGATE) THEN
  ASM_REWRITE_TAC[GPSD_GLINV] THEN ASM_SIMP_TAC[GROUP_INV_INV]);;

let GPSD_UPPER_FACTS = prove
 (`!(r:A ring) (m:A^2^2).
     m IN group_carrier(general_linear_group r) /\ m$2$1 = ring_0 r
     ==> ring_matrix_trace r m = ring_add r (m$1$1) (m$2$2) /\
         ring_matrix_det r m = ring_mul r (m$1$1) (m$2$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  UNDISCH_TAC `ring_matrix r (m:A^2^2)` THEN
  REWRITE_TAC[GPSD_ENTRIES_2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL]);;

let GPSD_UPPER_SANDWICH = prove
 (`!(r:A ring) (n1:A^2^2) m n2.
     n1 IN group_carrier(general_linear_group r) /\
     m IN group_carrier(general_linear_group r) /\
     n2 IN group_carrier(general_linear_group r) /\
     n1$2$1 = ring_0 r /\ m$2$1 = ring_0 r /\ n2$2$1 = ring_0 r /\
     n1$1$1 = ring_1 r /\ n1$2$2 = ring_1 r /\
     n2$1$1 = ring_1 r /\ n2$2$2 = ring_1 r
     ==> (ring_matrix_mul r n1 (ring_matrix_mul r m n2))$2$1 = ring_0 r /\
         (ring_matrix_mul r n1 (ring_matrix_mul r m n2))$1$1 = m$1$1 /\
         (ring_matrix_mul r n1 (ring_matrix_mul r m n2))$2$2 = m$2$2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`; `n2:A^2^2`]
    RING_MATRIX_UPPER_MUL) THEN
  ASM_REWRITE_TAC[GPSD_UPPER_LOWER_2; DIMINDEX_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n1:A^2^2`;
                 `ring_matrix_mul r (m:A^2^2) (n2:A^2^2)`]
    RING_MATRIX_UPPER_MUL) THEN
  ASM_REWRITE_TAC[GPSD_UPPER_LOWER_2; DIMINDEX_2; RING_MATRIX_MUL] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ARITH] THEN
  UNDISCH_TAC `ring_matrix r (m:A^2^2)` THEN
  REWRITE_TAC[GPSD_ENTRIES_2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1]);;

let GPSD_GL_QUOTIENT2 = prove
 (`!(r:A ring) (x:A^2^2) y n a n0 a0.
     x IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r) /\
     n IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     n0 IN group_carrier(general_linear_group r) /\
     a0 IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (ring_matrix_mul r
             (ring_matrix_mul r (group_inv (general_linear_group r) x)
                (ring_matrix_mul r n a)) y)
           (group_inv (general_linear_group r)
             (ring_matrix_mul r
               (ring_matrix_mul r (group_inv (general_linear_group r) x)
                  (ring_matrix_mul r n0 a0)) y)) =
         ring_matrix_mul r (group_inv (general_linear_group r) x)
           (ring_matrix_mul r
             (ring_matrix_mul r n
               (ring_matrix_mul r
                 (group_mul (general_linear_group r) a
                    (group_inv (general_linear_group r) a0))
                 (group_inv (general_linear_group r) n0))) x)`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

(* The quotient of two points x^-1 n(t) d y, x^-1 n(t0) d0 y with diagonal   *)
(* rational d, d0 is conjugate to an upper triangular matrix whose diagonal  *)
(* is that of e = d d0^-1: its trace and determinant are those of e.         *)

let GPSD_DIAG_QUOTIENT_INVARIANTS = prove
 (`!(k:A ring) (x:gpsd_adele^2^2) y (d:A^2^2) d0 t t0 e.
     number_field k /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     d IN group_carrier(general_linear_group k) /\
     d$1$2 = ring_0 k /\ d$2$1 = ring_0 k /\
     d0 IN group_carrier(general_linear_group k) /\
     d0$1$2 = ring_0 k /\ d0$2$1 = ring_0 k /\
     t IN ring_carrier(adele_ring k) /\ t0 IN ring_carrier(adele_ring k) /\
     group_mul (general_linear_group k) d
       (group_inv (general_linear_group k) d0) = e
     ==> e IN group_carrier(general_linear_group k) /\
         e$1$2 = ring_0 k /\ e$2$1 = ring_0 k /\
         e$1$1 IN ring_carrier k /\ e$2$2 IN ring_carrier k /\
         ring_matrix_trace (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (group_inv (general_linear_group(adele_ring k)) x)
                (ring_matrix_mul (adele_ring k)
                  (ring_mat2 (ring_1(adele_ring k)) t
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                  (ring_matrix_map (adele_map k) d))) y)
            (group_inv (general_linear_group(adele_ring k))
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (group_inv (general_linear_group(adele_ring k)) x)
                  (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) t0
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_matrix_map (adele_map k) d0))) y))) =
         adele_map k (ring_add k (e$1$1) (e$2$2)) /\
         ring_matrix_det (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (group_inv (general_linear_group(adele_ring k)) x)
                (ring_matrix_mul (adele_ring k)
                  (ring_mat2 (ring_1(adele_ring k)) t
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                  (ring_matrix_map (adele_map k) d))) y)
            (group_inv (general_linear_group(adele_ring k))
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (group_inv (general_linear_group(adele_ring k)) x)
                  (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) t0
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_matrix_map (adele_map k) d0))) y))) =
         adele_map k (ring_mul k (e$1$1) (e$2$2))`,
  let utm =
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele)
         (ring_0(adele_ring k)) (ring_1(adele_ring k)))
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map k) (e:A^2^2))
        (group_inv (general_linear_group(adele_ring k))
          (ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
             (ring_0(adele_ring k)) (ring_1(adele_ring k)))))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:2`,`:N`] DIAGONAL_SUBGROUP)) THEN
  REWRITE_TAC[subgroup_of; IN_ELIM_THM; GPSD_UPPER_LOWER_2] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(e:A^2^2) IN group_carrier(general_linear_group k) /\
    e$2$1 = ring_0 k /\ e$1$2 = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_THEN
     `group_mul (general_linear_group k) (d:A^2^2)
        (group_inv (general_linear_group k) d0) = e`
     (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A^2^2)$1$1 IN ring_carrier k /\ e$2$2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(e:A^2^2) IN group_carrier(general_linear_group k)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; GPSD_ENTRIES_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    group_inv (general_linear_group(adele_ring k))
      (ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
         (ring_0(adele_ring k)) (ring_1(adele_ring k))) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map k) (d:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map k) (d0:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map k) (e:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (ring_matrix_map (adele_map k) (d:A^2^2))
      (group_inv (general_linear_group(adele_ring k))
         (ring_matrix_map (adele_map k) (d0:A^2^2))) =
    ring_matrix_map (adele_map k) (e:A^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_THEN
     `group_mul (general_linear_group k) (d:A^2^2)
        (group_inv (general_linear_group k) d0) = e`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GPSD_IMG_MUL; GROUP_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GPSD_GL_QUOTIENT2] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):gpsd_adele^2^2->(gpsd_adele^2^2->bool)->bool`,utm),
     `group_carrier(general_linear_group(adele_ring (k:A ring))
        :(gpsd_adele^2^2)group)`))
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_CLOSED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:gpsd_adele^2^2`; utm]
    GPSD_CONJ_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele) (ring_0(adele_ring k))
               (ring_1(adele_ring (k:A ring)))`;
    `ring_matrix_map (adele_map (k:A ring)) (e:A^2^2)`;
    `group_inv (general_linear_group(adele_ring (k:A ring)))
      (ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
         (ring_0(adele_ring k)) (ring_1(adele_ring k)))`]
    GPSD_UPPER_SANDWICH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_UNIPOTENT_INV; RING_MAT2_COMPONENT;
                 RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; utm] GPSD_UPPER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]);;

(* The trace and the determinant are continuous from GL2 of the adeles to    *)
(* the adeles.                                                               *)

let GPSD_CONTINUOUS_TRACE_DET = prove
 (`!k:A ring.
     number_field k
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           adele_topology k)
          (ring_matrix_trace (adele_ring k):gpsd_adele^2^2->gpsd_adele) /\
         continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           adele_topology k)
          (ring_matrix_det (adele_ring k):gpsd_adele^2^2->gpsd_adele)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`]
    (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
   [EXISTS_TAC
     `\g1:gpsd_adele^2^2.
        ring_add (adele_ring (k:A ring)) (g1$1$1) (g1$2$2)`;
    EXISTS_TAC
     `\g1:gpsd_adele^2^2.
        ring_sub (adele_ring (k:A ring))
          (ring_mul (adele_ring k) (g1$1$1) (g1$2$2))
          (ring_mul (adele_ring k) (g1$1$2) (g1$2$1))`] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                 IN_GENERAL_LINEAR_GROUP] THEN
     SIMP_TAC[RING_MATRIX_TRACE_DET_2];
     ALL_TAC]) THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD_PAIRED THEN ASM_SIMP_TAC[ARITH];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL_PAIRED THEN
    ASM_SIMP_TAC[ARITH]]);;

(* A quadratic equation a (t - a) = d has at most two roots in a field; the  *)
(* diagonal matrices with trace and determinant in finite sets are finitely  *)
(* many.                                                                     *)

let GPSD_QUADRATIC_ROOTS_FINITE = prove
 (`!(k:A ring) t d.
     field k /\ t IN ring_carrier k
     ==> FINITE {a | a IN ring_carrier k /\
                     ring_mul k a (ring_sub k t a) = d}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `{a:A | a IN ring_carrier k /\ ring_mul k a (ring_sub k t a) = d} = {}`
  THEN ASM_REWRITE_TAC[FINITE_EMPTY] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{a0:A, ring_sub k t a0}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_ELIM_THM; IN_INSERT;
              NOT_IN_EMPTY] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `a0:A`; `t:A`] (INTEGRAL_DOMAIN_RULE
   `!r (a:A) a0 t.
      integral_domain r /\ a IN ring_carrier r /\ a0 IN ring_carrier r /\
      t IN ring_carrier r /\
      ring_mul r a (ring_sub r t a) = ring_mul r a0 (ring_sub r t a0)
      ==> a = a0 \/ a = ring_sub r t a0`)) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let GPSD_DIAG_FINITE = prove
 (`!(k:A ring) ft fd.
     field k /\ FINITE ft /\ FINITE fd /\ ft SUBSET ring_carrier k
     ==> FINITE {e:A^2^2 |
                 e$1$2 = ring_0 k /\ e$2$1 = ring_0 k /\
                 e$1$1 IN ring_carrier k /\ e$2$2 IN ring_carrier k /\
                 ring_add k (e$1$1) (e$2$2) IN ft /\
                 ring_mul k (e$1$1) (e$2$2) IN fd}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{ring_mat2 a (ring_0 k) (ring_0 k) (ring_sub k t a):A^2^2 | t,a |
     t IN ft /\
     a IN {a | a IN ring_carrier k /\ ring_mul k a (ring_sub k t a) IN fd}}`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC GPSD_QUADRATIC_ROOTS_FINITE THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `e:A^2^2` THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_add k ((e:A^2^2)$1$1) (e$2$2)`;
                        `(e:A^2^2)$1$1`] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k ((e:A^2^2)$1$1) (e$2$2)) (e$1$1) = e$2$2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r (x:A) y. x IN ring_carrier r /\ y IN ring_carrier r
                  ==> ring_sub r (ring_add r x y) x = y`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]);;

let GPS_DIAGONAL_COUNT = prove
 (`!(k:A ring) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?n. !x y.
           x IN group_carrier(general_linear_group(adele_ring k)) /\
           y IN group_carrier(general_linear_group(adele_ring k))
           ==> FINITE {d | (d:A^2^2) IN
                           group_carrier(general_linear_group k) /\
                           d$1$2 = ring_0 k /\ d$2$1 = ring_0 k /\
                           ?t. t IN ring_carrier(adele_ring k) /\
                               (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_mul (adele_ring k)
                                   (group_inv
                                     (general_linear_group(adele_ring k)) x)
                                   (ring_matrix_mul (adele_ring k)
                                     (ring_mat2 (ring_1(adele_ring k)) t
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)))
                                     (ring_matrix_map (adele_map k) d)))
                                 y) IN c} /\
               CARD {d | (d:A^2^2) IN group_carrier(general_linear_group k) /\
                         d$1$2 = ring_0 k /\ d$2$1 = ring_0 k /\
                         ?t. t IN ring_carrier(adele_ring k) /\
                             (ring_matrix_mul (adele_ring k)
                               (ring_matrix_mul (adele_ring k)
                                 (group_inv
                                   (general_linear_group(adele_ring k)) x)
                                 (ring_matrix_mul (adele_ring k)
                                   (ring_mat2 (ring_1(adele_ring k)) t
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k)))
                                   (ring_matrix_map (adele_map k) d)))
                               y) IN c} <= n`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:gpsd_adele^2^2->bool`;
                 `c:gpsd_adele^2^2->bool`] GPSD_COMPACT_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cq = {u:gpsd_adele^2^2 |
          ?a b. a IN c /\ b IN c /\
                u = ring_matrix_mul (adele_ring (k:A ring)) a
                      (group_inv (general_linear_group(adele_ring k)) b)}` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_CONTINUOUS_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {a:A | a IN ring_carrier k /\
                  adele_map k a IN
                  IMAGE (ring_matrix_trace (adele_ring k))
                        (cq:gpsd_adele^2^2->bool)} /\
    FINITE {a:A | a IN ring_carrier k /\
                  adele_map k a IN
                  IMAGE (ring_matrix_det (adele_ring k))
                        (cq:gpsd_adele^2^2->bool)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ADELE_MAP_FINITE_IN_COMPACT THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsd_adele^2^2)topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{a:A | a IN ring_carrier k /\
            adele_map k a IN
            IMAGE (ring_matrix_trace (adele_ring k))
                  (cq:gpsd_adele^2^2->bool)}`;
    `{a:A | a IN ring_carrier k /\
            adele_map k a IN
            IMAGE (ring_matrix_det (adele_ring k))
                  (cq:gpsd_adele^2^2->bool)}`] GPSD_DIAG_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    EXISTS_TAC (mk_comb(`CARD:((A^2^2)->bool)->num`,rand(concl th)))) THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC GROUP_SUBSET_FINITE_QUOTIENTS THEN
  EXISTS_TAC `general_linear_group (k:A ring):(A^2^2)group` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:A^2^2`; `d0:A^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t:gpsd_adele` STRIP_ASSUME_TAC))))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t0:gpsd_adele` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`; `d:A^2^2`;
    `d0:A^2^2`; `t:gpsd_adele`; `t0:gpsd_adele`;
    `group_mul (general_linear_group k) (d:A^2^2)
       (group_inv (general_linear_group k) d0)`]
    GPSD_DIAG_QUOTIENT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (has "ring_matrix_trace"));
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (has "ring_matrix_det"))] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN EXPAND_TAC "cq" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The box average. The measures chosen by @ (the Haar measures of the       *)
(* adeles and of GL2 of the adeles) and the basis chosen by @ are what their *)
(* descriptions say; OCaml names for these terms, for instantiations.        *)
(* ------------------------------------------------------------------------- *)

let gpsd_ma_tm =
 `@m:gpsd_adele measure_space.
     haar_measure (ring_additive_group(adele_ring (k:A ring)))
                  (adele_topology k) m`;;

let gpsd_w0_tm =
 `@w:num->A.
     free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
                (extension_degree (subfield_generated k {},k) I) w`;;

let gpsd_nb_tm =
 `measure_scale
   (inv(measure_value
         (@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                (adele_topology k) m)
         (adelic_box k
           (@w. free_basis (integer_ring,ring_of_integers k)
                  (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w))))
   (restrict_measure
     (@m. haar_measure (ring_additive_group(adele_ring k))
            (adele_topology k) m)
     (adelic_box k
       (@w. free_basis (integer_ring,ring_of_integers k)
              (ring_of_int k)
              (extension_degree (subfield_generated k {},k) I) w)))`;;

let gpsd_haar_tm =
 `@m:(gpsd_adele^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
       (general_linear_topology (adele_ring k) (adele_topology k)) m`;;

let GPSD_CHOICES = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m) /\
         free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
           (extension_degree (subfield_generated k {},k) I)
           (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w) /\
         haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k))
           (@m:(gpsd_adele^2^2)measure_space.
               haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 m)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC SELECT_CONV THEN
  ASM_SIMP_TAC[ADELE_RING_HAAR_EXISTS; RING_OF_INTEGERS_FREE;
               EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]);;

(* The slice (t,y) |-> f(x^-1 n(t)^-1 y) is continuous on adeles x GL2.      *)

let GPSD_BOX_SLICE_CONTINUOUS = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
          (prod_topology (adele_topology k)
             (general_linear_topology (adele_ring k) (adele_topology k)),
           euclidean)
          (\p. f(ring_matrix_mul (adele_ring k)
                  (group_inv (general_linear_group(adele_ring k)) x)
                  (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k))
                      (ring_mat2 (ring_1(adele_ring k)) (FST p)
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                    (SND p))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GPSD_TOPGROUP) THEN
  SUBGOAL_THEN
   `(\p:gpsd_adele#gpsd_adele^2^2.
       (f:gpsd_adele^2^2->complex)
        (ring_matrix_mul (adele_ring (k:A ring))
          (group_inv (general_linear_group(adele_ring k)) x)
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring k))
              (ring_mat2 (ring_1(adele_ring k)) (FST p)
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
            (SND p)))) =
    f o (\p. group_mul (general_linear_group(adele_ring k))
               (group_inv (general_linear_group(adele_ring k)) x)
               (group_mul (general_linear_group(adele_ring k))
                 (group_inv (general_linear_group(adele_ring k))
                   (ring_mat2 (ring_1(adele_ring k)) (FST p)
                      (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                 (SND p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; GPSD_GLMUL]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
    :(gpsd_adele^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\p:gpsd_adele#gpsd_adele^2^2.
        ring_mat2 (ring_1(adele_ring (k:A ring))) (FST p)
                  (ring_0(adele_ring k)) (ring_1(adele_ring k))) =
    (\t. ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                   (ring_1(adele_ring k))) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GL2_UNIPOTENT THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  SIMP_TAC[topological_ring]);;


let GPSD_BOX_SLICE_CONTINUOUS_T = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x y.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map (adele_topology k,euclidean)
          (\t. f(ring_matrix_mul (adele_ring k)
                  (group_inv (general_linear_group(adele_ring k)) x)
                  (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k))
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                    y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOX_SLICE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `continuous_map
     (adele_topology (k:A ring),
      prod_topology (adele_topology k)
        (general_linear_topology (adele_ring k) (adele_topology k)))
     (\t:gpsd_adele. t,(y:gpsd_adele^2^2))`
  MP_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF; FST; SND]);;

(* The average over the normalized box of t |-> f(x^-1 n(t)^-1 y), for any  *)
(* Haar measure mA of the adeles and any basis w0: continuous in y, the      *)
(* slice is integrable, a nonzero average has a nonzero value of f behind    *)
(* it, and it is bounded by a bound of f.                                    *)

let GPSD_BOX_GENERIC = prove
 (`!(k:A ring) mA (w0:num->A) nb (f:gpsd_adele^2^2->complex) x.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) mA /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w0 /\
     measure_scale (inv(measure_value mA (adelic_box k w0)))
       (restrict_measure mA (adelic_box k w0)) = nb /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_carrier nb = adelic_box k w0 /\
         adelic_box k w0 SUBSET ring_carrier(adele_ring k) /\
         continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean)
          (\y. measure_integral nb
                (\t. f(ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k))
                            (ring_mat2 (ring_1(adele_ring k)) t
                               (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                          y)))) /\
         (!y. y IN group_carrier(general_linear_group(adele_ring k))
              ==> measure_integrable nb
                   (\t. f(ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k))
                            (ring_mat2 (ring_1(adele_ring k)) t
                               (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                          y)))) /\
         (!y. (!t. t IN adelic_box k w0
                   ==> f(ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k))
                            (ring_mat2 (ring_1(adele_ring k)) t
                               (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                          y)) = Cx(&0))
              ==> measure_integral nb
                   (\t. f(ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k))
                            (ring_mat2 (ring_1(adele_ring k)) t
                               (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                          y))) = Cx(&0)) /\
         (!bv y. y IN group_carrier(general_linear_group(adele_ring k)) /\
                 (!g1. norm(f g1) <= bv)
                 ==> norm(measure_integral nb
                      (\t. f(ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k))
                            (ring_mat2 (ring_1(adele_ring k)) t
                               (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                          y)))) <=
                     &2 * bv * measure_value nb (adelic_box k w0))`,
  let fftm =
   `\p:gpsd_adele#gpsd_adele^2^2.
       (f:gpsd_adele^2^2->complex)
        (ring_matrix_mul (adele_ring (k:A ring))
          (group_inv (general_linear_group(adele_ring k)) x)
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring k))
              (ring_mat2 (ring_1(adele_ring k)) (FST p)
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
            (SND p)))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:num->A`; `mA:gpsd_adele measure_space`;
                 `nb:gpsd_adele measure_space`]
    ADELIC_BOX_HAAR_MEASURE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `kc:gpsd_adele->bool` STRIP_ASSUME_TAC)))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOX_SLICE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u. open_in (adele_topology (k:A ring)) u
        ==> {t | t IN adelic_box k (w0:num->A) /\ t IN u} IN
            measure_sets (nb:gpsd_adele measure_space)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INTER] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        ==> measure_integrable (nb:gpsd_adele measure_space)
             (\t. (f:gpsd_adele^2^2->complex)
                  (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k)) x)
                    (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k))
                        (ring_mat2 (ring_1(adele_ring k)) t
                           (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                      y)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:gpsd_adele^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`adele_topology (k:A ring)`;
                          `kc:gpsd_adele->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GPSD_BOX_SLICE_CONTINUOUS_T THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TOPSPACE_ADELE_TOPOLOGY];
    MP_TAC(ISPECL
     [`adele_topology (k:A ring)`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
       :(gpsd_adele^2^2)topology`;
      `nb:gpsd_adele measure_space`; `kc:gpsd_adele->bool`; fftm]
     CONTINUOUS_MAP_MEASURE_INTEGRAL_PARAMETER) THEN
    ASM_REWRITE_TAC[FST; SND];
    X_GEN_TAC `y:gpsd_adele^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`nb:gpsd_adele measure_space`;
      `\t. (f:gpsd_adele^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
             (group_inv (general_linear_group(adele_ring k)) x)
             (ring_matrix_mul (adele_ring k)
               (group_inv (general_linear_group(adele_ring k))
                 (ring_mat2 (ring_1(adele_ring k)) t
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
               (y:gpsd_adele^2^2)))`] MEASURE_INTEGRAL_ZERO_ON) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`bv:real`; `y:gpsd_adele^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`nb:gpsd_adele measure_space`;
      `\t. (f:gpsd_adele^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
             (group_inv (general_linear_group(adele_ring k)) x)
             (ring_matrix_mul (adele_ring k)
               (group_inv (general_linear_group(adele_ring k))
                 (ring_mat2 (ring_1(adele_ring k)) t
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
               (y:gpsd_adele^2^2)))`; `bv:real`]
      MEASURE_INTEGRAL_NORM_BOUND) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The box average of the definitions file (the measures chosen by @): it is *)
(* continuous, has a compact set of adeles behind its nonzero values, and is *)
(* bounded by a constant times a bound of f.                                 *)
(* ------------------------------------------------------------------------- *)

let GPSD_BOXAVG_CONTINUOUS = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean)
          (cbd_box_average k f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_ma_tm; gpsd_w0_tm; gpsd_nb_tm;
                 `f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
    GPSD_BOX_GENERIC) THEN
  ASM_REWRITE_TAC[cbd_box_average] THEN SIMP_TAC[]);;

let GPSD_BOXAVG_SUPPORT = prove
 (`!k:A ring.
     number_field k
     ==> ?kc. compact_in (adele_topology k) kc /\
              !(f:gpsd_adele^2^2->complex) x y.
                 continuous_map
                  (general_linear_topology (adele_ring k) (adele_topology k),
                   euclidean) f /\
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 ~(cbd_box_average k f x y = Cx(&0))
                 ==> ?t. t IN kc /\
                         ~(f(ring_matrix_mul (adele_ring k)
                              (group_inv (general_linear_group(adele_ring k))
                                 x)
                              (ring_matrix_mul (adele_ring k)
                                (group_inv
                                  (general_linear_group(adele_ring k))
                                  (ring_mat2 (ring_1(adele_ring k)) t
                                     (ring_0(adele_ring k))
                                     (ring_1(adele_ring k))))
                                y)) = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_w0_tm] ADELIC_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `kc:gpsd_adele->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_ma_tm; gpsd_w0_tm; gpsd_nb_tm;
                 `f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
    GPSD_BOX_GENERIC) THEN
  ASM_REWRITE_TAC[cbd_box_average] THEN
  DISCH_THEN(MP_TAC o SPEC `y:gpsd_adele^2^2` o el 4 o CONJUNCTS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]);;

let GPSD_BOXAVG_BOUND = prove
 (`!k:A ring.
     number_field k
     ==> ?mb. &0 <= mb /\
              !(f:gpsd_adele^2^2->complex) x y bv.
                 continuous_map
                  (general_linear_topology (adele_ring k) (adele_topology k),
                   euclidean) f /\
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 y IN group_carrier(general_linear_group(adele_ring k)) /\
                 (!g1. norm(f g1) <= bv)
                 ==> norm(cbd_box_average k f x y) <= mb * bv`,
  let mvtm = list_mk_comb
   (`measure_value:gpsd_adele measure_space->(gpsd_adele->bool)->real`,
    [gpsd_nb_tm; mk_comb(`adelic_box (k:A ring)`,gpsd_w0_tm)]) in
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC (mk_binop `( * ):real->real->real` `&2` mvtm) THEN
  SIMP_TAC[REAL_LE_MUL; REAL_POS; MEASURE_VALUE_POS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_ma_tm; gpsd_w0_tm; gpsd_nb_tm;
                 `f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
    GPSD_BOX_GENERIC) THEN
  ASM_REWRITE_TAC[cbd_box_average] THEN
  DISCH_THEN(MP_TAC o SPECL [`bv:real`; `y:gpsd_adele^2^2`] o el 5 o
    CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let GPSD_BOXAVG_CC = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean)
          (\y. if y IN group_carrier(general_linear_group(adele_ring k))
               then cbd_box_average k f x y else Cx(&0)) /\
         (?cpt. compact_in
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  cpt /\
                !pt. ~(pt IN cpt)
                     ==> (if pt IN
                             group_carrier(general_linear_group(adele_ring k))
                          then cbd_box_average k f x pt else Cx(&0)) =
                         Cx(&0))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `cbd_box_average (k:A ring) (f:gpsd_adele^2^2->complex) x` THEN
    ASM_SIMP_TAC[GPSD_BOXAVG_CONTINUOUS; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` GPSD_BOXAVG_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:gpsd_adele->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup"))) THEN
  EXISTS_TAC
   `{y:gpsd_adele^2^2 |
       ?t c. t IN kc /\ c IN cpt /\
             y = group_mul (general_linear_group(adele_ring (k:A ring)))
                  (group_mul (general_linear_group(adele_ring k))
                    (ring_mat2 (ring_1(adele_ring k)) t
                       (ring_0(adele_ring k)) (ring_1(adele_ring k))) x)
                  c}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ADELE_GL2_UNIPOTENT_TRANSLATES_COMPACT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `pt:gpsd_adele^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "nin") THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "sup" (MP_TAC o SPECL
   [`f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
    `pt:gpsd_adele^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:gpsd_adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSD_GL2_MEMBERS; COMPACT_IN_SUBSET_TOPSPACE; SUBSET;
                  TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  REMOVE_THEN "nin" MP_TAC THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`t:gpsd_adele`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k))
          (ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele)
             (ring_0(adele_ring k)) (ring_1(adele_ring k))))
        (pt:gpsd_adele^2^2))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The measure data; the adelic kernel as a finite sum; it sees the values   *)
(* of the function on the group only; the constant term of the kernel is the *)
(* kernel of the box average cut off to the group, at the point (1,y).       *)
(* ------------------------------------------------------------------------- *)

let GPSD_OMEGA_FACTS = prove
 (`!(k:A ring) alpha beta s0 nuz omega.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega
     ==> omega IN measure_sets nuz /\
         measure_carrier(restrict_measure nuz omega) = omega /\
         (!z. z IN omega ==> ring_unit (adele_ring k) z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_measure_data; fundamental_domain; haar_measure;
              radon_measure] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM]);;

let GPSD_KERNEL_FINITE = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x y.
     number_field k /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> FINITE {q:A^2^2 |
                 q IN group_carrier(general_linear_group k) /\
                 ~(f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_map (adele_map k) q)) y) = Cx(&0))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{q:A^2^2 | q IN group_carrier(general_linear_group k) /\
               ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (ring_matrix_inv (adele_ring k) (x:gpsd_adele^2^2))
                  (ring_matrix_map (adele_map k) q)) (y:gpsd_adele^2^2) IN
               cpt}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; GPSD_GLINV] THEN ASM_MESON_TAC[]]);;

let GPSD_KERNEL_VSUM = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x y.
     number_field k /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> adelic_kernel k f x y =
         vsum {q:A^2^2 |
                 q IN group_carrier(general_linear_group k) /\
                 ~(f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_map (adele_map k) q)) y) = Cx(&0))}
              (\q. f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_mul (adele_ring k)
                        (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_map (adele_map k) q)) y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GPSD_KERNEL_FINITE) THEN
  REWRITE_TAC[adelic_kernel; adelic_kernel_on; LET_DEF; LET_END_DEF;
              TAUT `p /\ p /\ q <=> p /\ q`] THEN
  SIMP_TAC[]);;

let GPSD_KERNEL_ON_G = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) f' x y.
     number_field k /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     (!g1. g1 IN group_carrier(general_linear_group(adele_ring k))
          ==> f g1 = f' g1)
     ==> adelic_kernel k f x y = adelic_kernel k f' x y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel; adelic_kernel_on; LET_DEF; LET_END_DEF;
              TAUT `p /\ p /\ q <=> p /\ q`] THEN
  SUBGOAL_THEN
   `!c:A^2^2.
      c IN group_carrier(general_linear_group k)
      ==> (f:gpsd_adele^2^2->complex)
           (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k)
               (group_inv (general_linear_group(adele_ring k)) x)
               (ring_matrix_map (adele_map k) c)) y) =
          f'(ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k)
               (group_inv (general_linear_group(adele_ring k)) x)
               (ring_matrix_map (adele_map k) c)) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[GPSD_GL_CLOSED; GPSD_GL2_MEMBERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{c:A^2^2 | c IN group_carrier(general_linear_group k) /\
               ~((f:gpsd_adele^2^2->complex)
                  (ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_matrix_map (adele_map k) c)) y) = Cx(&0))} =
    {c:A^2^2 | c IN group_carrier(general_linear_group k) /\
               ~(f'(ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_matrix_map (adele_map k) c)) y) = Cx(&0))}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let GPSD_KERNEL_CONST_AS_KERNEL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex) x y.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_kernel_const k nuz omega xc f x y =
         cbd_kernel k nuz omega xc
          (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
               then cbd_box_average k f x g1 else Cx(&0))
          (group_id(general_linear_group(adele_ring k))) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_kernel_const; cbd_kernel] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_adele^2^2->bool`;
                 `nuz:gpsd_adele measure_space`; `omega:gpsd_adele->bool`]
    GPSD_OMEGA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:B->real^N) = measure_integral m g1`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsd_adele` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC GPSD_KERNEL_ON_G THEN
  ASM_SIMP_TAC[GROUP_ID] THEN
  ASM_SMT_TAC[GPSD_GL_CLOSED; GPSD_GL2_MEMBERS]);;
(* ------------------------------------------------------------------------- *)
(* The unipotent group N = {n(b)} acting on GL2 of a field on the left: the  *)
(* products, and a reduction map rho that picks one element n(-beta(q)) q    *)
(* in every orbit (beta = q12/q22 when q21 = 0, else q11/q21): rho q is      *)
(* diagonal for upper triangular q, and rho commutes with diag(e,1).         *)
(* ------------------------------------------------------------------------- *)

let GPSD_UNIPOTENT_MUL_MAT2 = prove
 (`!(r:A ring) s a b c d.
     s IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
     c IN ring_carrier r /\ d IN ring_carrier r
     ==> ring_matrix_mul r (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
           (ring_mat2 a b c d) =
         ring_mat2 (ring_add r a (ring_mul r s c))
                   (ring_add r b (ring_mul r s d)) c d /\
         ring_matrix_mul r (ring_mat2 s (ring_0 r) (ring_0 r) (ring_1 r))
           (ring_mat2 a b c d) =
         ring_mat2 (ring_mul r s a) (ring_mul r s b) c d`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LID;
           RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL]);;

let GPSD_UNIPOTENT_IN_GL = prove
 (`!(r:A ring) t.
     t IN ring_carrier r
     ==> ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r) IN
         group_carrier(general_linear_group r)`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
           RING_UNIT_1]);;

let GPSD_UNIPOTENT_ACT = prove
 (`!(r:A ring) s t (q:A^2^2).
     s IN ring_carrier r /\ t IN ring_carrier r /\
     q IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
           (ring_matrix_mul r
             (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) q) =
         ring_matrix_mul r
           (ring_mat2 (ring_1 r) (ring_add r s t) (ring_0 r) (ring_1 r)) q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GPSD_GLMUL] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GPSD_UNIPOTENT_IN_GL] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_UNIPOTENT_MUL]);;

let GPSD_UNIPOTENT_ZERO = prove
 (`!(r:A ring) (q:A^2^2).
     q IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r)) q = q`,
  SIMP_TAC[GSYM RING_MATRIX_1_MAT2; IN_GENERAL_LINEAR_GROUP;
           RING_MATRIX_MUL_LID]);;

let GPSD_UNIPOTENT_ENTRIES = prove
 (`!(r:A ring) t (q:A^2^2).
     t IN ring_carrier r /\ q IN group_carrier(general_linear_group r)
     ==> (ring_matrix_mul r
           (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) q)$2$1 = q$2$1 /\
         (ring_matrix_mul r
           (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) q)$1$2 =
         ring_add r (q$1$2) (ring_mul r t (q$2$2))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[GPSD_UNIPOTENT_MUL_MAT2; RING_MAT2_COMPONENT]);;

let GPSD_UNIPOTENT_INJ = prove
 (`!(r:A ring) b b' (q:A^2^2).
     b IN ring_carrier r /\ b' IN ring_carrier r /\
     q IN group_carrier(general_linear_group r) /\
     ring_matrix_mul r (ring_mat2 (ring_1 r) b (ring_0 r) (ring_1 r)) q =
     ring_matrix_mul r (ring_mat2 (ring_1 r) b' (ring_0 r) (ring_1 r)) q
     ==> b = b'`,
  REWRITE_TAC[GPSD_GLMUL] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (r:A ring):(A^2^2)group`;
    `ring_mat2 (ring_1 r) (b:A) (ring_0 r) (ring_1 r)`;
    `ring_mat2 (ring_1 r) (b':A) (ring_0 r) (ring_1 r)`; `q:A^2^2`]
   GROUP_MUL_RCANCEL) THEN
  ASM_SIMP_TAC[GPSD_UNIPOTENT_IN_GL; RING_MAT2_EQ]);;

let GPSD_DIAG_UNIPOTENT = prove
 (`!(r:A ring) e t (q:A^2^2).
     e IN ring_carrier r /\ t IN ring_carrier r /\
     q IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r (ring_mat2 e (ring_0 r) (ring_0 r) (ring_1 r))
           (ring_matrix_mul r
             (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) q) =
         ring_matrix_mul r
           (ring_mat2 (ring_1 r) (ring_mul r e t) (ring_0 r) (ring_1 r))
           (ring_matrix_mul r
             (ring_mat2 e (ring_0 r) (ring_0 r) (ring_1 r)) q)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[GPSD_UNIPOTENT_MUL_MAT2; RING_ADD; RING_MUL; RING_MAT2_EQ] THEN
  SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL_ASSOC; RING_MUL]);;

let GPSD_FIELD_DET_NZ = prove
 (`!(k:A ring) a b c d.
     field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
     ring_unit k (ring_sub k (ring_mul k a d) (ring_mul k b c)) /\
     c = ring_0 k
     ==> ~(d = ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0; FIELD_UNIT]);;

let GPSD_BETA = prove
 (`!k:A ring.
     field k
     ==> ?bet:A^2^2->A.
           (!q. q IN group_carrier(general_linear_group k)
                ==> bet q IN ring_carrier k) /\
           (!q s. q IN group_carrier(general_linear_group k) /\
                  s IN ring_carrier k
                  ==> bet(ring_matrix_mul k
                           (ring_mat2 (ring_1 k) s (ring_0 k) (ring_1 k))
                           q) =
                      ring_add k s (bet q)) /\
           (!q e. q IN group_carrier(general_linear_group k) /\
                  e IN ring_carrier k /\ ~(e = ring_0 k)
                  ==> bet(ring_matrix_mul k
                           (ring_mat2 e (ring_0 k) (ring_0 k) (ring_1 k))
                           q) =
                      ring_mul k e (bet q)) /\
           (!q. q IN group_carrier(general_linear_group k) /\
                q$2$1 = ring_0 k
                ==> ring_add k (q$1$2)
                      (ring_mul k (ring_neg k (bet q)) (q$2$2)) =
                    ring_0 k)`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `\q:A^2^2. if q$2$1 = ring_0 k
              then ring_mul k (q$1$2) (ring_inv k (q$2$2))
              else ring_mul k (q$1$1) (ring_inv k (q$2$1))` THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[GPSD_UNIPOTENT_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_INV];
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
       [ASM_MESON_TAC[GPSD_FIELD_DET_NZ]; ALL_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (b:A) s d i.
        b IN ring_carrier r /\ s IN ring_carrier r /\ d IN ring_carrier r /\
        i IN ring_carrier r /\ ring_mul r d i = ring_1 r
        ==> ring_mul r (ring_add r b (ring_mul r s d)) i =
            ring_add r s (ring_mul r b i)`) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GPSD_FIELD_DET_NZ]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (b:A) d i.
        b IN ring_carrier r /\ d IN ring_carrier r /\
        i IN ring_carrier r /\ ring_mul r d i = ring_1 r
        ==> ring_add r b (ring_mul r (ring_neg r (ring_mul r b i)) d) =
            ring_0 r`) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]]);;

let GPSD_UNIPOTENT_REDUCTION = prove
 (`!k:A ring.
     field k
     ==> ?rho:A^2^2->A^2^2.
          (!q. q IN group_carrier(general_linear_group k)
               ==> rho q IN group_carrier(general_linear_group k) /\
                   ?b. b IN ring_carrier k /\
                       q = ring_matrix_mul k
                            (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k))
                            (rho q)) /\
          (!q b. q IN group_carrier(general_linear_group k) /\
                 b IN ring_carrier k
                 ==> rho(ring_matrix_mul k
                          (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) q) =
                     rho q) /\
          (!q. q IN group_carrier(general_linear_group k)
               ==> (rho q)$2$1 = q$2$1) /\
          (!q. q IN group_carrier(general_linear_group k) /\
               q$2$1 = ring_0 k
               ==> (rho q)$1$2 = ring_0 k) /\
          (!q e. q IN group_carrier(general_linear_group k) /\
                 e IN ring_carrier k /\ ~(e = ring_0 k)
                 ==> rho(ring_matrix_mul k
                          (ring_mat2 e (ring_0 k) (ring_0 k) (ring_1 k)) q) =
                     ring_matrix_mul k
                       (ring_mat2 e (ring_0 k) (ring_0 k) (ring_1 k))
                       (rho q))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `bet:A^2^2->A` STRIP_ASSUME_TAC o
    MATCH_MP GPSD_BETA) THEN
  EXISTS_TAC
   `\q:A^2^2. ring_matrix_mul k
                (ring_mat2 (ring_1 k) (ring_neg k (bet q)) (ring_0 k)
                           (ring_1 k)) q` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:A^2^2` THEN DISCH_TAC;
    MAP_EVERY X_GEN_TAC [`q:A^2^2`; `b:A`] THEN STRIP_TAC;
    X_GEN_TAC `q:A^2^2` THEN DISCH_TAC;
    X_GEN_TAC `q:A^2^2` THEN STRIP_TAC;
    MAP_EVERY X_GEN_TAC [`q:A^2^2`; `e:A`] THEN STRIP_TAC] THEN
  (SUBGOAL_THEN
    `(bet:A^2^2->A) q IN ring_carrier k /\
     ring_neg k (bet q) IN ring_carrier k`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC]) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GPSD_GL_CLOSED; GPSD_UNIPOTENT_IN_GL];
      EXISTS_TAC `(bet:A^2^2->A) q` THEN
      ASM_SIMP_TAC[GPSD_UNIPOTENT_ACT; RING_ADD_RNEG; GPSD_UNIPOTENT_ZERO]];
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_neg k (ring_add k b ((bet:A^2^2->A) q)) IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_ADD]; ALL_TAC] THEN
    ASM_SIMP_TAC[GPSD_UNIPOTENT_ACT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r (b:A) x. b IN ring_carrier r /\ x IN ring_carrier r
                  ==> ring_add r (ring_neg r (ring_add r b x)) b =
                      ring_neg r x`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GPSD_UNIPOTENT_ENTRIES];
    ASM_SIMP_TAC[GPSD_UNIPOTENT_ENTRIES];
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[GPSD_DIAG_UNIPOTENT; RING_MUL_RNEG]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel regrouped along N(k): for a function hh that vanishes off a    *)
(* compact set, the sum over GL2(k) of hh(x^-1 q y) is the sum, over any     *)
(* finite set W of reduced matrices that contains the reductions of the      *)
(* support, of the sums over b in k of hh(x^-1 n(b) r y).                    *)
(* ------------------------------------------------------------------------- *)

let GPSD_IMG_UNIPOTENT = prove
 (`!(k:A ring) b (r:A^2^2).
     number_field k /\ b IN ring_carrier k /\
     r IN group_carrier(general_linear_group k)
     ==> ring_matrix_map (adele_map k)
           (ring_matrix_mul k
             (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) r) =
         ring_matrix_mul (adele_ring k)
           (ring_mat2 (ring_1(adele_ring k)) (adele_map k b)
              (ring_0(adele_ring k)) (ring_1(adele_ring k)))
           (ring_matrix_map (adele_map k) r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `adele_ring (k:A ring)`; `adele_map (k:A ring)`;
    `ring_mat2 (ring_1 k) (b:A) (ring_0 k) (ring_1 k)`; `r:A^2^2`]
   RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MAT2] THEN ASM_SIMP_TAC[RING_0; RING_1] THEN
    UNDISCH_TAC `(r:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th])]);;

let GPSD_VSUM_USUM_CONG = prove
 (`!(s:B->bool) (f:B->complex) g1.
     (!b. b IN s ==> f b = g1 b) /\ FINITE {b | b IN s /\ ~(f b = Cx(&0))}
     ==> vsum {b | b IN s /\ ~(f b = Cx(&0))} f = family_sum s g1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{b:B | b IN s /\ ~((g1:B->complex) b = vec 0)} =
    {b | b IN s /\ ~(f b = Cx(&0))}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B->bool`; `g1:B->complex`] USUM_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let GPSD_USUM_ZERO = prove
 (`!(s:B->bool) (g1:B->complex).
     (!b. b IN s ==> g1 b = Cx(&0)) ==> family_sum s g1 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B->bool`; `g1:B->complex`] USUM_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{x:B | x IN s /\ ~((g1:B->complex) x = vec 0)} = {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0] THEN SIMP_TAC[]);;

let GPSD_REGROUP = prove
 (`!k:A ring.
     number_field k
     ==> ?rho:A^2^2->A^2^2.
          (!q. q IN group_carrier(general_linear_group k)
               ==> rho q IN group_carrier(general_linear_group k) /\
                   rho(rho q) = rho q /\ (rho q)$2$1 = q$2$1 /\
                   ?b. b IN ring_carrier k /\
                       q = ring_matrix_mul k
                            (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k))
                            (rho q)) /\
          (!q b. q IN group_carrier(general_linear_group k) /\
                 b IN ring_carrier k
                 ==> rho(ring_matrix_mul k
                          (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) q) =
                     rho q) /\
          (!q. q IN group_carrier(general_linear_group k) /\
               q$2$1 = ring_0 k
               ==> (rho q)$1$2 = ring_0 k) /\
          (!q e. q IN group_carrier(general_linear_group k) /\
                 e IN ring_carrier k /\ ~(e = ring_0 k)
                 ==> rho(ring_matrix_mul k
                          (ring_mat2 e (ring_0 k) (ring_0 k) (ring_1 k)) q) =
                     ring_matrix_mul k
                       (ring_mat2 e (ring_0 k) (ring_0 k) (ring_1 k))
                       (rho q)) /\
          (!(hh:gpsd_adele^2^2->complex) x y wr.
             (?cpt. compact_in
                     (general_linear_topology (adele_ring k)
                        (adele_topology k)) cpt /\
                    !pt. ~(pt IN cpt) ==> hh pt = Cx(&0)) /\
             x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k)) /\
             FINITE wr /\
             (!r. r IN wr
                  ==> r IN group_carrier(general_linear_group k) /\
                      rho r = r) /\
             (!q. q IN group_carrier(general_linear_group k) /\
                  ~(hh(ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k)) x)
                          (ring_matrix_map (adele_map k) q)) y) = Cx(&0))
                  ==> rho q IN wr)
             ==> adelic_kernel k hh x y =
                 vsum wr
                  (\r. family_sum (ring_carrier k)
                        (\b. hh(ring_matrix_mul (adele_ring k)
                               (ring_matrix_mul (adele_ring k)
                                 (group_inv
                                   (general_linear_group(adele_ring k)) x)
                                 (ring_matrix_mul (adele_ring k)
                                   (ring_mat2 (ring_1(adele_ring k))
                                      (adele_map k b)
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k)))
                                   (ring_matrix_map (adele_map k) r)))
                               y))))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `rho:A^2^2->A^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2 (LABEL_TAC "r2")
     (CONJUNCTS_THEN2 (LABEL_TAC "r3") (CONJUNCTS_THEN2 (LABEL_TAC "r4")
       (LABEL_TAC "r5"))))) o MATCH_MP GPSD_UNIPOTENT_REDUCTION) THEN
  SUBGOAL_THEN
   `!q:A^2^2. q IN group_carrier(general_linear_group k)
              ==> (rho:A^2^2->A^2^2)(rho q) = rho q`
  (LABEL_TAC "idem") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `rho:A^2^2->A^2^2` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`hh:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`;
    `wr:(A^2^2)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wred") (LABEL_TAC "wsup")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `hh:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
    GPSD_KERNEL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hh:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
    GPSD_KERNEL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\(b:A) (q:A^2^2).
       ring_matrix_mul k (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) q`;
    `rho:A^2^2->A^2^2`;
    `group_carrier(general_linear_group (k:A ring)):(A^2^2)->bool`;
    `ring_carrier (k:A ring)`;
    `\q:A^2^2. (hh:gpsd_adele^2^2->complex)
        (ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring k)) x)
            (ring_matrix_map (adele_map k) q)) y)`]
    VSUM_REGROUP_BY_REDUCTION) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GPSD_GL_CLOSED; GPSD_UNIPOTENT_IN_GL] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[GPSD_UNIPOTENT_INJ];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") SUBST1_TAC) THEN
  W(fun (asl,w) ->
     let l,r = dest_eq w in
     let vs = rator(rator r) and imset = rand(rator l) and ff = rand r in
     SUBGOAL_THEN (mk_eq(r,mk_comb(mk_comb(vs,imset),ff))) SUBST1_TAC) THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `r:A^2^2` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nim")) THEN
    USE_THEN "wred" (MP_TAC o SPEC `r:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    MATCH_MP_TAC GPSD_USUM_ZERO THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    REMOVE_THEN "nim" (MP_TAC o
      SPEC `ring_matrix_mul k
             (ring_mat2 (ring_1 k) (b:A) (ring_0 k) (ring_1 k))
             (r:A^2^2)` o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    ASM_SIMP_TAC[GPSD_IMG_UNIPOTENT; GPSD_GL_CLOSED; GPSD_UNIPOTENT_IN_GL];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(rho:A^2^2->A^2^2) q IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC GPSD_VSUM_USUM_CONG THEN CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GPSD_IMG_UNIPOTENT];
    ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Annihilated functions: the constant term of the kernel vanishes.          *)
(* ------------------------------------------------------------------------- *)

let GPSD_CSUPP_TREE = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex).
     number_field k /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
     ==> compact_in
          (general_linear_topology (adele_ring k) (adele_topology k))
          (general_linear_topology (adele_ring k) (adele_topology k)
           closure_of
           {g1 | g1 IN group_carrier(general_linear_group(adele_ring k)) /\
                ~(f g1 = Cx(&0))})`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `cpt:gpsd_adele^2^2->bool` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY]]);;

let GPSD_ADELE_MAP_CARRIER = prove
 (`!(k:A ring) b.
     number_field k /\ b IN ring_carrier k
     ==> adele_map k b IN ring_carrier(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let GPSD_HAAR_CARRIER = prove
 (`!G top (m:B measure_space).
     haar_measure G top m ==> measure_carrier m = topspace top`,
  REWRITE_TAC[haar_measure; radon_measure] THEN SIMP_TAC[]);;

let GPSD_GL_ID_CANCEL = prove
 (`!(r:A ring) (n:A^2^2) a w.
     n IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     w IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (ring_matrix_mul r
             (group_inv (general_linear_group r)
                (group_id (general_linear_group r)))
             (ring_matrix_mul r n a)) w =
         ring_matrix_mul r n (ring_matrix_mul r a w) /\
         ring_matrix_mul r
           (ring_matrix_mul r
             (group_inv (general_linear_group r)
                (group_id (general_linear_group r))) a) w =
         ring_matrix_mul r a w`,
  REWRITE_TAC[GPSD_GLMUL] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL; GROUP_MUL_ASSOC]);;

(* If n(t) y lies in a compact set for some adele t, then n(b) y lies in a   *)
(* fixed larger compact set for some b in k (adeles = k + a compact set).    *)

let GPSD_UNIPOTENT_COMPACT_REDUCE = prove
 (`!(k:A ring) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?c'. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               c' /\
              !t y. t IN ring_carrier(adele_ring k) /\
                    y IN group_carrier(general_linear_group(adele_ring k)) /\
                    ring_matrix_mul (adele_ring k)
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))) y IN
                    c
                    ==> ?b. b IN ring_carrier k /\
                            ring_matrix_mul (adele_ring k)
                              (ring_mat2 (ring_1(adele_ring k))
                                 (adele_map k b) (ring_0(adele_ring k))
                                 (ring_1(adele_ring k))) y IN c'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_w0_tm] ADELIC_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:gpsd_adele->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `{y:gpsd_adele^2^2 |
       ?t u. t IN kc /\ u IN c /\
             y = group_mul (general_linear_group(adele_ring (k:A ring)))
                  (group_mul (general_linear_group(adele_ring k))
                    (ring_mat2 (ring_1(adele_ring k)) t
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (group_id (general_linear_group(adele_ring k))))
                  u}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ADELE_GL2_UNIPOTENT_TRANSLATES_COMPACT THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:gpsd_adele`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_w0_tm;
                 `ring_neg (adele_ring (k:A ring)) t`]
    ADELIC_BOX_UNIQUE_TRANSLATE) THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add (adele_ring (k:A ring)) (adele_map k (b:A))
       (ring_neg (adele_ring k) t)`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele)
          (ring_0(adele_ring k)) (ring_1(adele_ring k)))
       (y:gpsd_adele^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_map k (b:A) IN ring_carrier(adele_ring (k:A ring)) /\
    ring_neg (adele_ring k) (t:gpsd_adele) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GPSD_ADELE_MAP_CARRIER; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (adele_ring (k:A ring)) (adele_map k (b:A))
      (ring_neg (adele_ring k) t) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GPSD_UNIPOTENT_IN_GL] THEN
  REWRITE_TAC[GSYM GPSD_GLMUL] THEN
  ASM_SIMP_TAC[GPSD_UNIPOTENT_ACT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(RING_RULE
   `!r (u:A) t. u IN ring_carrier r /\ t IN ring_carrier r
                ==> ring_add r (ring_add r u (ring_neg r t)) t = u`) THEN
  ASM_REWRITE_TAC[]);;

(* The sum over b in k of the box averages at n(b) yy is a constant times    *)
(* the integral over all adeles (cuspunfold.ml), which the third clause of   *)
(* cbd_annihilated_by writes as bb x (diag(a,1) yy) - bb x yy.               *)

let GPSD_ANN_USUM = prove
 (`!k:A ring.
     number_field k
     ==> ?cv. !a (f:gpsd_adele^2^2->complex)
                (bv:gpsd_adele^2^2->gpsd_adele^2^2->complex) x yy.
           continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k),
             euclidean) f /\
           (?cpt. compact_in
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   cpt /\
                  !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
           x IN group_carrier(general_linear_group(adele_ring k)) /\
           yy IN group_carrier(general_linear_group(adele_ring k)) /\
           (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k))
                  ==> measure_integral
                        (@m. haar_measure (ring_additive_group(adele_ring k))
                               (adele_topology k) m)
                        (\t. f(ring_matrix_mul (adele_ring k)
                                (ring_matrix_mul (adele_ring k)
                                   (group_inv
                                     (general_linear_group(adele_ring k)) x)
                                   (ring_mat2 (ring_1(adele_ring k)) t
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k))))
                                y)) =
                      bv x (ring_matrix_mul (adele_ring k)
                             (ring_matrix_map (adele_map k)
                                (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                             y) -
                      bv x y)
           ==> family_sum (ring_carrier k)
                 (\b. cbd_box_average k f x
                       (ring_matrix_mul (adele_ring k)
                         (ring_mat2 (ring_1(adele_ring k)) (adele_map k b)
                            (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                         yy)) =
               cv * (bv x (ring_matrix_mul (adele_ring k)
                             (ring_matrix_map (adele_map k)
                                (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                             yy) -
                     bv x yy)`,
  let cvtm = list_mk_comb
   (`measure_value:gpsd_adele measure_space->(gpsd_adele->bool)->real`,
    [gpsd_ma_tm; mk_comb(`adelic_box (k:A ring)`,gpsd_w0_tm)]) in
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC (mk_comb(`Cx`,mk_comb(`inv:real->real`,cvtm))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cl"))))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`measure_carrier:gpsd_adele measure_space
                    ->gpsd_adele->bool`,gpsd_ma_tm),
          `ring_carrier(adele_ring (k:A ring))`))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSD_HAAR_CARRIER; TOPSPACE_ADELE_TOPOLOGY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_ma_tm; gpsd_w0_tm;
                 `f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
                 `yy:gpsd_adele^2^2`] ADELE_GL2_BOX_AVERAGE_USUM) THEN
  ASM_SIMP_TAC[GPSD_CSUPP_TREE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[cbd_box_average; GPSD_GLMUL] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REMOVE_THEN "cl" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `yy:gpsd_adele^2^2`]) THEN
  ASM_REWRITE_TAC[GPSD_GLMUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:B->real^N) = measure_integral m g1`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:gpsd_adele` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[GROUP_INV; GPSD_UNIPOTENT_IN_GL]);;

(* The reduced r with bx (r y') not 0 are finitely many when bx has compact  *)
(* support modulo the unipotent adeles.                                      *)

let GPSD_ANN_SUPPORT_FINITE = prove
 (`!(k:A ring) (rho:A^2^2->A^2^2) (bx:gpsd_adele^2^2->complex) c y'.
     number_field k /\
     (!q b. q IN group_carrier(general_linear_group k) /\
            b IN ring_carrier k
            ==> rho(ring_matrix_mul k
                     (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) q) =
                rho q) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
       c /\
     y' IN group_carrier(general_linear_group(adele_ring k)) /\
     (!yy. yy IN group_carrier(general_linear_group(adele_ring k)) /\
           ~(bx yy = Cx(&0))
           ==> ?t. t IN ring_carrier(adele_ring k) /\
                   ring_matrix_mul (adele_ring k)
                     (ring_mat2 (ring_1(adele_ring k)) t
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))) yy IN
                   c)
     ==> FINITE {r:A^2^2 |
                 r IN group_carrier(general_linear_group k) /\ rho r = r /\
                 ~(bx(ring_matrix_mul (adele_ring k)
                       (ring_matrix_map (adele_map k) r) y') = Cx(&0))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r2")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sup"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:gpsd_adele^2^2->bool`]
    GPSD_UNIPOTENT_COMPACT_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':gpsd_adele^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "red"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c':gpsd_adele^2^2->bool`;
    `group_id(general_linear_group(adele_ring (k:A ring)))
     :gpsd_adele^2^2`; `y':gpsd_adele^2^2`]
   ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[GROUP_ID; GPSD_GLINV] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (rho:A^2^2->A^2^2)
     {q | q IN group_carrier(general_linear_group k) /\
          ring_matrix_mul (adele_ring k)
           (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring k))
               (group_id(general_linear_group(adele_ring k))))
             (ring_matrix_map (adele_map k) q)) (y':gpsd_adele^2^2) IN c'}`
  THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `r:A^2^2` THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (r:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "sup" (MP_TAC o SPEC
   `ring_matrix_mul (adele_ring (k:A ring))
     (ring_matrix_map (adele_map k) (r:A^2^2)) (y':gpsd_adele^2^2)`) THEN
  ASM_SIMP_TAC[GPSD_GL_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:gpsd_adele` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "red" (MP_TAC o SPECL
   [`t:gpsd_adele`;
    `ring_matrix_mul (adele_ring (k:A ring))
     (ring_matrix_map (adele_map k) (r:A^2^2)) (y':gpsd_adele^2^2)`]) THEN
  ASM_SIMP_TAC[GPSD_GL_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_matrix_mul k (ring_mat2 (ring_1 k) (b:A) (ring_0 k) (ring_1 k))
      (r:A^2^2)` THEN
  ASM_SIMP_TAC[GPSD_GL_CLOSED; GPSD_UNIPOTENT_IN_GL; GPSD_IMG_UNIPOTENT;
               GPSD_GL_ID_CANCEL; GPSD_ADELE_MAP_CARRIER]);;

(* A telescoping sum: if d and its inverse map the set red into itself and   *)
(* be has finite support on red, the sum of be(d r) - be(r) over a finite    *)
(* subset of red that contains both supports is 0.                           *)

let GPSD_VSUM_SHIFT_DIFF = prove
 (`!(G:B group) (red:B->bool) d (be:B->complex) pd.
     d IN group_carrier G /\ red SUBSET group_carrier G /\
     (!r. r IN red
          ==> group_mul G d r IN red /\
              group_mul G (group_inv G d) r IN red) /\
     FINITE {r | r IN red /\ ~(be r = Cx(&0))} /\
     FINITE pd /\ pd SUBSET red
     ==> FINITE (pd UNION
                 {r | r IN red /\ ~(be(group_mul G d r) = Cx(&0))} UNION
                 {r | r IN red /\ ~(be r = Cx(&0))}) /\
         vsum (pd UNION
               {r | r IN red /\ ~(be(group_mul G d r) = Cx(&0))} UNION
               {r | r IN red /\ ~(be r = Cx(&0))})
              (\r. be(group_mul G d r) - be r) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s2 = {r:B | r IN red /\ ~((be:B->complex) r = Cx(&0))}` THEN
  ABBREV_TAC
   `s1 = {r:B | r IN red /\
                ~((be:B->complex)(group_mul G d r) = Cx(&0))}` THEN
  SUBGOAL_THEN `FINITE (s1:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\r:B. group_mul G (group_inv G d) r) s2` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `r:B` THEN STRIP_TAC THEN
    EXISTS_TAC `group_mul G d r:B` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(r:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (pd UNION s1 UNION s2:B->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[VSUM_SUB] THEN REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `vsum (pd UNION s1 UNION s2)
         (\r:B. (be:B->complex)(group_mul G d r)) =
    vsum s1 (\r. be(group_mul G d r)) /\
    vsum (pd UNION s1 UNION s2) (be:B->complex) = vsum s2 be`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    (CONJ_TAC THENL [SET_TAC[]; ALL_TAC]) THEN
    MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; COMPLEX_VEC_0] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\r:B. group_mul G d r) s1 = s2` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `r':B` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[];
      STRIP_TAC THEN
      EXISTS_TAC `group_mul G (group_inv G d) r':B` THEN
      SUBGOAL_THEN
       `group_mul G d (group_mul G (group_inv G d) r') = r':B`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `(r':B) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\r:B. group_mul G d r`; `be:B->complex`; `s1:B->bool`]
    VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "s1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[GROUP_MUL_LCANCEL; SUBSET];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF; VECTOR_SUB_REFL; COMPLEX_VEC_0]]);;

(* The kernel of the (cut-off) box average of an annihilated function        *)
(* vanishes at (1,y') for every y': regroup along N(k), use the third clause *)
(* of cbd_annihilated_by, and telescope with r |-> diag(a,1) r.              *)

let GPSD_ANN_KERNEL_ZERO = prove
 (`!(k:A ring) a (f:gpsd_adele^2^2->complex) x y'.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     cbd_annihilated_by k a f /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y' IN group_carrier(general_linear_group(adele_ring k))
     ==> adelic_kernel k
           (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
                then cbd_box_average k f x g1 else Cx(&0))
           (group_id(general_linear_group(adele_ring k))) y' = Cx(&0)`,
  let hhtm =
   `\g1:gpsd_adele^2^2.
       if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
       then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1 else Cx(&0)`
  and dtm = `ring_mat2 (a:A) (ring_0 k) (ring_0 k) (ring_1 (k:A ring))`
  and redtm =
   `{r:A^2^2 | r IN group_carrier(general_linear_group (k:A ring)) /\
               (rho:A^2^2->A^2^2) r = r}`
  and betm =
   `\r:A^2^2. (bv:gpsd_adele^2^2->gpsd_adele^2^2->complex) x
        (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_map (adele_map k) r) (y':gpsd_adele^2^2))`
  and idtm =
   `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`
  and imtm = `IMAGE:(A^2^2->A^2^2)->((A^2^2)->bool)->(A^2^2)->bool`
  and vstm = `vsum:((A^2^2)->bool)->((A^2^2)->complex)->complex` in
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_annihilated_by] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `bv:gpsd_adele^2^2->gpsd_adele^2^2->complex`
         (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2
           (LABEL_TAC "cs") (LABEL_TAC "cl"))))))
     STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `rho:A^2^2->A^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "p1") (CONJUNCTS_THEN2 (LABEL_TAC "p2")
     (CONJUNCTS_THEN2 (LABEL_TAC "p4") (CONJUNCTS_THEN2 (LABEL_TAC "p5")
       (LABEL_TAC "rg"))))) o MATCH_MP GPSD_REGROUP) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `cv:complex` (LABEL_TAC "us") o
    MATCH_MP GPSD_ANN_USUM) THEN
  REMOVE_THEN "cs" (MP_TAC o SPEC `x:gpsd_adele^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:gpsd_adele^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup")) o CONJUNCT2) THEN
  MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (a:A) IN ring_carrier k /\ ~(ring_inv k a = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a:A) (ring_0 k) (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k) /\
    ring_mat2 (ring_inv k (a:A)) (ring_0 k) (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group k)
      (ring_mat2 (a:A) (ring_0 k) (ring_0 k) (ring_1 k)) =
    ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM GPSD_GLINV] THEN
    MATCH_MP_TAC RING_MATRIX_INV_MAT2_DIAG THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring))
      (ring_mat2 (a:A) (ring_0 k) (ring_0 k) (ring_1 k)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOXAVG_CC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `rho:A^2^2->A^2^2`;
    `(bv:gpsd_adele^2^2->gpsd_adele^2^2->complex) x`;
    `c:gpsd_adele^2^2->bool`; `y':gpsd_adele^2^2`]
   GPSD_ANN_SUPPORT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; hhtm; idtm; `y':gpsd_adele^2^2`]
    GPSD_KERNEL_FINITE) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(ISPECL
     [`general_linear_group (k:A ring):(A^2^2)group`; redtm; dtm; betm;
      mk_comb(mk_comb(imtm,`rho:A^2^2->A^2^2`),rand(concl th))]
     GPSD_VSUM_SHIFT_DIFF)) THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    ASM_SIMP_TAC[GPSD_GL_CLOSED; FINITE_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let wtm = rand(concl(CONJUNCT1 th)) in
    STRIP_ASSUME_TAC th THEN
    SUBGOAL_THEN
     (mk_forall(`r:A^2^2`,mk_imp(mk_comb(mk_comb(
        `(IN):A^2^2->((A^2^2)->bool)->bool`,`r:A^2^2`),wtm),
        `(r:A^2^2) IN group_carrier(general_linear_group (k:A ring)) /\
         (rho:A^2^2->A^2^2) r = r`)))
    (LABEL_TAC "wred") THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      USE_THEN "p1" (fun p1 -> SMT_TAC[p1]);
      ALL_TAC] THEN
    REMOVE_THEN "rg" (MP_TAC o SPECL
     [hhtm; idtm; `y':gpsd_adele^2^2`; wtm]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ID] THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC (mk_comb(mk_comb(vstm,wtm),
     `\r:A^2^2. (cv:complex) *
        ((bv:gpsd_adele^2^2->gpsd_adele^2^2->complex) x
          (ring_matrix_mul (adele_ring (k:A ring))
            (ring_matrix_map (adele_map k)
              (ring_matrix_mul k
                (ring_mat2 (a:A) (ring_0 k) (ring_0 k) (ring_1 k)) r))
            (y':gpsd_adele^2^2)) -
         bv x (ring_matrix_mul (adele_ring k)
                (ring_matrix_map (adele_map k) r) y'))`)) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; COMPLEX_MUL_RZERO]]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "wred" (MP_TAC o SPEC `r:A^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (r:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `family_sum (ring_carrier (k:A ring))
     (\b. cbd_box_average k (f:gpsd_adele^2^2->complex) x
           (ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_1(adele_ring k)) (adele_map k b)
                (ring_0(adele_ring k)) (ring_1(adele_ring k)))
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k) (r:A^2^2))
               (y':gpsd_adele^2^2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC USUM_CONG_ON_SET THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1(adele_ring k)) (adele_map k (b:A))
        (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GPSD_UNIPOTENT_IN_GL; GPSD_ADELE_MAP_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GPSD_GL_ID_CANCEL; GPSD_GL_CLOSED];
    ALL_TAC] THEN
  USE_THEN "us" (MP_TAC o SPECL
   [`a:A`; `f:gpsd_adele^2^2->complex`;
    `bv:gpsd_adele^2^2->gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (r:A^2^2)) (y':gpsd_adele^2^2)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GPSD_GL_CLOSED]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GPSD_GLMUL] THEN
  ASM_SIMP_TAC[GPSD_IMG_MUL; GROUP_MUL_ASSOC]);;

let GPS_KERNEL_ANN = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc a (f:gpsd_adele^2^2->complex) x y.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     cbd_annihilated_by k a f /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> (cbd_kernel_const k nuz omega xc f x y) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       STRIP_ASSUME_TAC)))))) THEN
  REWRITE_TAC[cbd_kernel_const] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_adele^2^2->bool`;
                 `nuz:gpsd_adele measure_space`; `omega:gpsd_adele->bool`]
    GPSD_OMEGA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (nuz:gpsd_adele measure_space) omega`;
    `\z. (xc:gpsd_adele->complex) z *
         adelic_kernel (k:A ring)
           (cbd_box_average k (f:gpsd_adele^2^2->complex) x)
           (group_id(general_linear_group(adele_ring k)))
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) z)
              (y:gpsd_adele^2^2))`] MEASURE_INTEGRAL_ZERO_ON) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `z:gpsd_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) (z:gpsd_adele))
      (y:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSD_GL_CLOSED; GPSD_GL2_MEMBERS]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `adelic_kernel (k:A ring)
      (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
           then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
           else Cx(&0))
      (group_id(general_linear_group(adele_ring k)))
      (ring_matrix_mul (adele_ring k)
         (ring_matrix_scalar (adele_ring k) (z:gpsd_adele))
         (y:gpsd_adele^2^2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GPSD_KERNEL_ON_G THEN ASM_SIMP_TAC[GROUP_ID];
    MATCH_MP_TAC GPSD_ANN_KERNEL_ZERO THEN EXISTS_TAC `a:A` THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The constant term of conv_op k f v at x is the integral of v against the  *)
(* box average of f at x (Fubini over the box and the group).                *)
(* ------------------------------------------------------------------------- *)

let GPSD_HAAR_LEFT_INVARIANT = prove
 (`!G top (m:B measure_space).
     haar_measure G top m ==> left_invariant_measure G m`,
  REWRITE_TAC[haar_measure] THEN SIMP_TAC[]);;

let GPSD_BOXAVG_CONV = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) v x.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      v /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable
          (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 m)
          (\z. v z * cbd_box_average k f x z) /\
         measure_integral
          (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 m)
          (\z. v z * cbd_box_average k f x z) =
         constant_term (general_linear_group(adele_ring k))
          (measure_scale
            (inv(measure_value
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m)
                  (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree
                             (subfield_generated k {},k) I) w))))
            (restrict_measure
              (@m. haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m)
              (adelic_box k
                (@w. free_basis (integer_ring,ring_of_integers k)
                       (ring_of_int k)
                       (extension_degree
                         (subfield_generated k {},k) I) w))))
          (\t. ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                         (ring_1(adele_ring k)))
          (conv_op k f v) x`,
  let boxtm = mk_comb(`adelic_box (k:A ring)`,gpsd_w0_tm) in
  let subtm = mk_comb(mk_comb(
    `subtopology:gpsd_adele topology->(gpsd_adele->bool)
                 ->gpsd_adele topology`,
    `adele_topology (k:A ring)`),boxtm) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_w0_tm; gpsd_ma_tm; gpsd_nb_tm]
    ADELIC_BOX_HAAR_MEASURE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `kc:gpsd_adele->bool` STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2) THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_adele^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(gpsd_adele^2^2)topology`;
    gpsd_haar_tm; subtm; gpsd_nb_tm;
    `\t:gpsd_adele. ring_mat2 (ring_1(adele_ring (k:A ring))) t
                      (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `IMAGE (\t:gpsd_adele. ring_mat2 (ring_1(adele_ring (k:A ring))) t
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)))
           (kc:gpsd_adele->bool)`;
    `v:gpsd_adele^2^2->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`]
   GROUP_HAAR_INTEGRAL_MUL_PARAMETRIC_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_SUBTOPOLOGY;
                 SECOND_COUNTABLE_ADELE_TOPOLOGY; GPSD_CSUPP_TREE;
                 CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[INTER_COMM];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `b:gpsd_adele` THEN
      ASM SET_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_box_average; GPSD_GLMUL; constant_term] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:C->real^N) = measure_integral m g1`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:gpsd_adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_UNIPOTENT_IN_GL THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TOPSPACE_ADELE_TOPOLOGY) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[conv_op; GROUP_MUL] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_adele^2^2)group`;
    gpsd_haar_tm; `v:gpsd_adele^2^2->complex`;
    `f:gpsd_adele^2^2->complex`;
    `ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele) (ring_0(adele_ring k))
               (ring_1(adele_ring (k:A ring)))`;
    `x:gpsd_adele^2^2`] RIGHT_CONVOLUTION_MUL_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GPSD_HAAR_LEFT_INVARIANT THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsd_adele^2^2)topology` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[right_convolution]]);;

let GPS_CONV_CONSTANT_TERM = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex) v x.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      v /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable
          (restrict_measure
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) s0)
          (\y. (cbd_kernel_const k nuz omega xc f x y) * v y) /\
         Cx((cbd_central_volume k nuz omega alpha beta)) *
         constant_term (general_linear_group(adele_ring k))
          (measure_scale
            (inv(measure_value
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m)
                  (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree
                             (subfield_generated k {},k) I) w))))
            (restrict_measure
              (@m. haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m)
              (adelic_box k
                (@w. free_basis (integer_ring,ring_of_integers k)
                       (ring_of_int k)
                       (extension_degree
                         (subfield_generated k {},k) I) w))))
          (\t. (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                          (ring_1(adele_ring k))))
          (conv_op k f v) x =
         measure_integral
          (restrict_measure
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) s0)
          (\y. (cbd_kernel_const k nuz omega xc f x y) * v y)`,
  let hhtm =
   `\g1:gpsd_adele^2^2.
       if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
       then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1 else Cx(&0)`
  and idtm =
   `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2` in
  let m0tm = mk_comb(mk_comb(
    `restrict_measure:(gpsd_adele^2^2)measure_space->(gpsd_adele^2^2->bool)
                      ->(gpsd_adele^2^2)measure_space`,gpsd_haar_tm),
    `s0:gpsd_adele^2^2->bool`) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOXAVG_CC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:gpsd_adele measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; hhtm; `v:gpsd_adele^2^2->complex`; idtm]
   GPS_KERNEL_CONV_OP) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `is_slab_fundamental_domain (k:A ring) alpha beta s0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_measure_data (k:A ring) alpha beta s0 nuz omega` THEN
    SIMP_TAC[cbd_measure_data];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_adele^2^2->bool`; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [m0tm;
    `\y. cbd_kernel_const (k:A ring) nuz omega xc
           (f:gpsd_adele^2^2->complex) x y * v y`;
    mk_abs(`y:gpsd_adele^2^2`,
     mk_binop `( * ):complex->complex->complex`
      (list_mk_comb(`cbd_kernel (k:A ring) nuz omega xc`,
                    [hhtm; idtm; `y:gpsd_adele^2^2`]))
      `(v:gpsd_adele^2^2->complex) y`)] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:gpsd_adele^2^2` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GPSD_KERNEL_CONST_AS_KERNEL THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
    GPSD_BOXAVG_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[conv_op; GROUP_ID; right_convolution] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`measure_carrier:(gpsd_adele^2^2)measure_space
                    ->gpsd_adele^2^2->bool`,gpsd_haar_tm),
          `group_carrier(general_linear_group(adele_ring (k:A ring)))
           :gpsd_adele^2^2->bool`))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSD_HAAR_CARRIER; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:C->real^N) = measure_integral m g1`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsd_adele^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

let GPS_KERNEL_CUSPIDAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex) v x.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      v /\
     cuspidal_fn (general_linear_group(adele_ring k))
      (measure_scale
        (inv(measure_value
              (@m. haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m)
              (adelic_box k
                (@w. free_basis (integer_ring,ring_of_integers k)
                       (ring_of_int k)
                       (extension_degree
                         (subfield_generated k {},k) I) w))))
        (restrict_measure
          (@m. haar_measure (ring_additive_group(adele_ring k))
                 (adele_topology k) m)
          (adelic_box k
            (@w. free_basis (integer_ring,ring_of_integers k)
                   (ring_of_int k)
                   (extension_degree
                     (subfield_generated k {},k) I) w))))
      (\t. (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                      (ring_1(adele_ring k)))) v /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable
          (restrict_measure
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) s0)
          (\y. ((cbd_kernel k nuz omega xc f x y) -
                (cbd_kernel_const k nuz omega xc f x y)) * v y) /\
         Cx((cbd_central_volume k nuz omega alpha beta)) *
         conv_op k f v x =
         measure_integral
          (restrict_measure
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) s0)
          (\y. ((cbd_kernel k nuz omega xc f x y) -
                (cbd_kernel_const k nuz omega xc f x y)) * v y)`,
  let m0tm = mk_comb(mk_comb(
    `restrict_measure:(gpsd_adele^2^2)measure_space->(gpsd_adele^2^2->bool)
                      ->(gpsd_adele^2^2)measure_space`,gpsd_haar_tm),
    `s0:gpsd_adele^2^2->bool`) in
  let cttm = list_mk_comb(
    `constant_term:(gpsd_adele^2^2)group->gpsd_adele measure_space
                   ->(gpsd_adele->gpsd_adele^2^2)
                   ->(gpsd_adele^2^2->complex)->gpsd_adele^2^2->complex`,
    [`general_linear_group(adele_ring (k:A ring)):(gpsd_adele^2^2)group`;
     gpsd_nb_tm;
     `\t:gpsd_adele. ring_mat2 (ring_1(adele_ring (k:A ring))) t
                       (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
     `conv_op (k:A ring) (f:gpsd_adele^2^2->complex) v`;
     `x:gpsd_adele^2^2`]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          ASSUME_TAC)))))))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:gpsd_adele measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
   GPS_KERNEL_CONV_OP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:gpsd_adele measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
   GPS_CONV_CONSTANT_TERM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (mk_eq(cttm,`Cx(&0)`)) SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                   `v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
      GPSD_BOXAVG_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; gpsd_haar_tm; gpsd_ma_tm; gpsd_w0_tm;
                   `v:gpsd_adele^2^2->complex`;
                   `f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
      ADELE_GL2_INTEGRAL_MUL_BOX_AVERAGE_EQ_ZERO) THEN
    ASM_SIMP_TAC[GPSD_CSUPP_TREE] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[cbd_box_average; GPSD_GLMUL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [m0tm;
    `\y. cbd_kernel (k:A ring) nuz omega xc
           (f:gpsd_adele^2^2->complex) x y * v y`;
    `\y. cbd_kernel_const (k:A ring) nuz omega xc
           (f:gpsd_adele^2^2->complex) x y * v y`] MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel identity for a cbd_test_fn, and ANN_KILLS: an annihilated      *)
(* function kills constant terms (ANN_KILLS uses ORB_DATA and ORB_VOLUME).   *)
(* ------------------------------------------------------------------------- *)

let ANN_KILLS = prove
 (`!(k:A ring) xh a f.
     number_field k /\ hecke_character k xh /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     (?c. compact_in
            (general_linear_topology (adele_ring k) (adele_topology k)) c /\
          !g1. ~(g1 IN c) ==> f g1 = Cx(&0)) /\
     cbd_annihilated_by k a f
     ==> cbd_kills_constant_terms k xh f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?cpt. compact_in
            (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k))
            cpt /\
          !pt. ~(pt IN cpt)
               ==> (f:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                      ->complex) pt = Cx(&0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cbd_kills_constant_terms; cuspidal_fn] THEN
  X_GEN_TAC `ph:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  STRIP_TAC THEN
  X_GEN_TAC `x0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` ORB_DATA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:real` (X_CHOOSE_THEN `beta:real`
    (X_CHOOSE_THEN `s0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
    (X_CHOOSE_THEN `nuz:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`
    (X_CHOOSE_THEN `omega:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`
     ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `omega:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`]
    ORB_VOLUME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `omega:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`;
    `xh:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `ph:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    GPS_CONV_CONSTANT_TERM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_integral
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
        s0)
      (\y. cbd_kernel_const (k:A ring) nuz omega xh f x0 y * ph y) = Cx(&0)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
        (s0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
      `\y. cbd_kernel_const (k:A ring) nuz omega xh f x0 y *
           (ph:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           y`;
      `\y:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(&0)`]
      MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `&0`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      DISCH_TAC THEN REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
      MATCH_MP_TAC GPS_KERNEL_ANN THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
        `s0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `a:A`] THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]];
    REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]]);;
(* ------------------------------------------------------------------------- *)
(* Siegel unions: they lie in the group, heights are bounded below on them,  *)
(* and their parts of bounded height lie in compact sets.                    *)
(* ------------------------------------------------------------------------- *)

let GPSD_LAMBDA_FST = prove
 (`!(m:((B->C)#D)^2^2) (s:B).
     (lambda i j. ((ring_matrix_map FST m)$i$j) s):C^2^2 =
     (lambda i j. FST(m$i$j) s)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2]);;

let GPSD_SIEGEL_UNION_MEM = prove
 (`!(k:A ring) t c u d1 d2 x.
     x IN siegel_union k t c u d1 d2 <=>
     ?x0 g1. x0 IN t /\ g1 IN centre_cut_siegel_set k c u d1 d2 /\
            x = ring_matrix_mul (adele_ring k) g1 x0`,
  REWRITE_TAC[siegel_union; SIMPLE_IMAGE; UNIONS_IMAGE; IN_ELIM_THM;
              IN_IMAGE] THEN
  MESON_TAC[]);;

let GPSD_CSS_HEIGHT = prove
 (`!(k:A ring) c u d1 d2 g1.
     number_field k /\ g1 IN centre_cut_siegel_set k c u d1 d2
     ==> g1 IN group_carrier(general_linear_group(adele_ring k)) /\
         adelic_height k g1 =
         product (complex_embeddings k)
           (\s. arch_local_height (lambda i j. FST(g1$i$j) s)) /\
         (!s. s IN complex_embeddings k
              ==> c <= arch_local_height (lambda i j. FST(g1$i$j) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(g1:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g1:gpsd_adele^2^2) IN
      adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))` THEN
    SIMP_TAC[adelic_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:gpsd_adele^2^2`;
                 `ring_1 (adele_ring (k:A ring))`]
    ADELIC_HEIGHT_LEVEL_ZERO_MUL_SCALAR) THEN
  ASM_REWRITE_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (g1:gpsd_adele^2^2)
      (ring_matrix_1 (adele_ring k)) = g1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
    UNDISCH_TAC
     `(g1:gpsd_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[arch_height; GPSD_LAMBDA_FST]]);;

let GPSD_SIEGEL_FACTS = prove
 (`!(k:A ring) t c u d1 d2.
     number_field k /\ FINITE t /\
     t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1
     ==> siegel_union k t c u d1 d2 SUBSET
         group_carrier(general_linear_group(adele_ring k)) /\
         (?kap. &0 < kap /\
                !x. x IN siegel_union k t c u d1 d2
                    ==> kap <= adelic_height k x) /\
         (!e. ?cv. compact_in
                    (general_linear_topology (adele_ring k) (adele_topology k))
                    cv /\
                   !x. x IN siegel_union k t c u d1 d2 /\
                       adelic_height k x <= e
                       ==> x IN cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GPSD_TOPGROUP) THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology (adele_ring (k:A ring))
                  (adele_topology k)) (t:gpsd_adele^2^2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`]
    ADELIC_HEIGHT_MUL_COMPACT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kappa:real` (X_CHOOSE_THEN `bv:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "bnd"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ABBREV_TAC `n = CARD(complex_embeddings (k:A ring))` THEN
  ABBREV_TAC `c0 = min c (&1)` THEN
  SUBGOAL_THEN `&0 < c0 /\ c0 <= &1 /\ c0 <= c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c0 pow n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g1:gpsd_adele^2^2.
      g1 IN centre_cut_siegel_set (k:A ring) c u d1 d2
      ==> g1 IN group_carrier(general_linear_group(adele_ring k)) /\
          c0 pow n <= adelic_height k g1 /\
          !s. s IN complex_embeddings k
              ==> arch_local_height (lambda i j. FST(g1$i$j) s) <=
                  adelic_height k g1 / c0 pow n`
  (LABEL_TAC "css") THENL
   [X_GEN_TAC `g1:gpsd_adele^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
                   `g1:gpsd_adele^2^2`] GPSD_CSS_HEIGHT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `lh (s:A->complex) =
      arch_local_height (lambda i j. FST((g1:gpsd_adele^2^2)$i$j) s)`
    THEN REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `!s:A->complex. s IN complex_embeddings k ==> c0 <= lh s`
    ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c0:real`; `complex_embeddings (k:A ring)`]
        PRODUCT_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MP_TAC(ISPECL [`lh:(A->complex)->real`; `complex_embeddings (k:A ring)`;
                   `s:A->complex`] PRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `&0 <= (lh:(A->complex)->real) s` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_TRANS; REAL_LT_IMP_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `c0 pow CARD(complex_embeddings (k:A ring) DELETE s)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; CARD_DELETE] THEN ARITH_TAC;
      MP_TAC(ISPECL [`c0:real`; `complex_embeddings (k:A ring) DELETE s`]
        PRODUCT_CONST) THEN
      ASM_REWRITE_TAC[FINITE_DELETE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; GPSD_SIEGEL_UNION_MEM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GPSD_GL_CLOSED; SUBSET];
    EXISTS_TAC `kappa * c0 pow n` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
    REWRITE_TAC[GPSD_SIEGEL_UNION_MEM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `kappa * adelic_height (k:A ring) g1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_SMT_TAC[]];
    X_GEN_TAC `e:real` THEN
    MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
                   `(e / kappa) / c0 pow n`]
      CENTRE_CUT_SIEGEL_SET_HEIGHT_CAP_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC
     `group_setmul (general_linear_group(adele_ring (k:A ring)))
       (centre_cut_siegel_set k c u d1 d2 INTER
        {g1:gpsd_adele^2^2 |
           !s. s IN complex_embeddings k
               ==> arch_local_height (lambda i j. FST(g1$i$j) s) <=
                   (e / kappa) / c0 pow n})
       t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GPSD_SIEGEL_UNION_MEM; group_setmul; IN_ELIM_THM; IN_INTER;
                GPSD_GLMUL] THEN
    X_GEN_TAC `x:gpsd_adele^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x0:gpsd_adele^2^2`
       (X_CHOOSE_THEN `g1:gpsd_adele^2^2` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`g1:gpsd_adele^2^2`; `x0:gpsd_adele^2^2`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    USE_THEN "css" (MP_TAC o SPEC `g1:gpsd_adele^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `adelic_height (k:A ring) (g1:gpsd_adele^2^2) / c0 pow n` THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_RDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS
     `adelic_height (k:A ring)
        (group_mul (general_linear_group(adele_ring k))
           (g1:gpsd_adele^2^2) x0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM GPSD_GLMUL] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant is multiplicative on the group, 1 on    *)
(* rational points and unipotent matrices, the square of the idele norm on   *)
(* scalar matrices; it is bounded above and below on Siegel unions.          *)
(* ------------------------------------------------------------------------- *)

let GPSD_IDELE_NORM_1 = prove
 (`!k:A ring. number_field k ==> idele_norm k (ring_1(adele_ring k)) = &1`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 (k:A ring)`] IDELE_NORM_ADELE_MAP) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o CONJUNCT1) THEN
  SIMP_TAC[]);;

let GPSD_NU = prove
 (`!k:A ring.
     number_field k
     ==> (!a b:gpsd_adele^2^2.
            a IN group_carrier(general_linear_group(adele_ring k)) /\
            b IN group_carrier(general_linear_group(adele_ring k))
            ==> idele_norm k (ring_matrix_det (adele_ring k)
                               (ring_matrix_mul (adele_ring k) a b)) =
                idele_norm k (ring_matrix_det (adele_ring k) a) *
                idele_norm k (ring_matrix_det (adele_ring k) b)) /\
         (!a:gpsd_adele^2^2.
            a IN group_carrier(general_linear_group(adele_ring k))
            ==> &0 < idele_norm k (ring_matrix_det (adele_ring k) a) /\
                idele_norm k (ring_matrix_det (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) a)) =
                inv(idele_norm k (ring_matrix_det (adele_ring k) a))) /\
         (!q:A^2^2.
            q IN group_carrier(general_linear_group k)
            ==> idele_norm k (ring_matrix_det (adele_ring k)
                               (ring_matrix_map (adele_map k) q)) = &1) /\
         (!t:gpsd_adele.
            t IN ring_carrier(adele_ring k)
            ==> idele_norm k (ring_matrix_det (adele_ring k)
                  (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                             (ring_1(adele_ring k)))) = &1) /\
         (!z:gpsd_adele.
            ring_unit (adele_ring k) z
            ==> idele_norm k (ring_matrix_det (adele_ring k)
                  (ring_matrix_scalar (adele_ring k) z:gpsd_adele^2^2)) =
                idele_norm k z pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b:gpsd_adele^2^2.
      a IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      b IN group_carrier(general_linear_group(adele_ring k))
      ==> idele_norm k (ring_matrix_det (adele_ring k)
                         (ring_matrix_mul (adele_ring k) a b)) =
          idele_norm k (ring_matrix_det (adele_ring k) a) *
          idele_norm k (ring_matrix_det (adele_ring k) b)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:gpsd_adele^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(a:gpsd_adele^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      DISCH_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_RINV_UNIQ THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`a:gpsd_adele^2^2`;
      `group_inv (general_linear_group(adele_ring (k:A ring)))
         (a:gpsd_adele^2^2)`]) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GPSD_GLMUL] THEN ASM_SIMP_TAC[GROUP_MUL_RINV] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1] THEN
    ASM_SIMP_TAC[GPSD_IDELE_NORM_1];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_DET_GLOBAL_POINTS THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_RZERO; RING_SUB_RZERO; GPSD_IDELE_NORM_1];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(z:gpsd_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2;
                 IDELE_NORM_MUL; REAL_POW_2]]);;

let GPSD_SIEGEL_DET = prove
 (`!(k:A ring) t c u d1 d2.
     number_field k /\ FINITE t /\
     t SUBSET group_carrier(general_linear_group(adele_ring k)) /\ &0 < d1
     ==> ?a1 b1.
           &0 < a1 /\
           !x. x IN siegel_union k t c u d1 d2
               ==> a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                   idele_norm k (ring_matrix_det (adele_ring k) x) <= b1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_NU) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "pos") (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ABBREV_TAC `n = CARD(complex_embeddings (k:A ring))` THEN
  MP_TAC(ISPECL
   [`\x:gpsd_adele^2^2.
        idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x)`;
    `t:gpsd_adele^2^2->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  MP_TAC(ISPECL
   [`\x:gpsd_adele^2^2.
        inv(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x))`;
    `t:gpsd_adele^2^2->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `bi:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `bu:real`) THEN
  EXISTS_TAC `d1 pow n * inv(abs bi + &1)` THEN
  EXISTS_TAC `d2 pow n * bu` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_INV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GPSD_SIEGEL_UNION_MEM] THEN X_GEN_TAC `x:gpsd_adele^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:gpsd_adele^2^2`
    (X_CHOOSE_THEN `g1:gpsd_adele^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
  REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g1:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (x0:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    UNDISCH_TAC
     `(g1:gpsd_adele^2^2) IN
      adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))` THEN
    SIMP_TAC[adelic_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:gpsd_adele^2^2`]
    IDELE_NORM_DET_ADELIC_LEVEL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (x0:gpsd_adele^2^2)) /\
    idele_norm k (ring_matrix_det (adele_ring k) x0) <= bu /\
    inv(idele_norm k (ring_matrix_det (adele_ring k) x0)) <= bi`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `d1 pow n <=
    product (complex_embeddings (k:A ring))
     (\s. norm(ring_matrix_det complex_ring
                ((lambda i j. FST((g1:gpsd_adele^2^2)$i$j) s):complex^2^2))) /\
    product (complex_embeddings (k:A ring))
     (\s. norm(ring_matrix_det complex_ring
                ((lambda i j. FST((g1:gpsd_adele^2^2)$i$j) s):complex^2^2))) <=
    d2 pow n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`d1:real`; `complex_embeddings (k:A ring)`]
      PRODUCT_CONST) THEN
    MP_TAC(ISPECL [`d2:real`; `complex_embeddings (k:A ring)`]
      PRODUCT_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONJ_TAC THEN MATCH_MP_TAC PRODUCT_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(abs bi + &1) <=
    idele_norm (k:A ring)
      (ring_matrix_det (adele_ring k) (x0:gpsd_adele^2^2))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE; REAL_LE_INV_EQ] THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character is bounded on the ideles whose norm lies in a band      *)
(* (compactness of the norm one ideles modulo the principal ideles and the   *)
(* continuous section of the idele norm).                                    *)
(* ------------------------------------------------------------------------- *)

let GPSD_SQUARE_BAND = prove
 (`!r a b. &0 < r /\ a <= r pow 2 /\ r pow 2 <= b
           ==> min (&1) a <= r /\ r <= max (&1) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r <= &1 ==> r pow 2 <= r) /\ (&1 <= r ==> r <= r pow 2)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN CONJ_TAC THEN DISCH_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let GPSD_HECKE_BAND_BOUND = prove
 (`!(k:A ring) xc a b.
     number_field k /\ hecke_character k xc /\ &0 < a
     ==> ?cx. &0 <= cx /\
              !z. ring_unit (adele_ring k) z /\
                  a <= idele_norm k z pow 2 /\ idele_norm k z pow 2 <= b
                  ==> norm(xc z) <= cx`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "xmul")
     (CONJUNCTS_THEN2 (LABEL_TAC "xprin") ASSUME_TAC))) ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w:gpsd_adele->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cov"))) o MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `sec:real->gpsd_adele`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sec"))) o MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
  SUBGOAL_THEN
   `!r. &0 < r
        ==> ring_unit (adele_ring (k:A ring)) ((sec:real->gpsd_adele) r)`
  (LABEL_TAC "secu") THENL
   [UNDISCH_TAC
     `continuous_map
       (subtopology euclideanreal {x | &0 < x},idele_topology (k:A ring))
       (sec:real->gpsd_adele)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY;
                 SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m1. &0 < m1 /\
         !x:gpsd_adele. x IN w ==> norm((xc:gpsd_adele->complex) x) <= m1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`idele_topology (k:A ring)`; `euclidean:(complex)topology`;
                   `xc:gpsd_adele->complex`; `w:gpsd_adele->bool`]
      IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m2. &0 < m2 /\
         !r. r IN real_interval[min (&1) a,max (&1) b]
             ==> norm((xc:gpsd_adele->complex) ((sec:real->gpsd_adele) r))
                 <= m2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`idele_topology (k:A ring)`; `euclidean:(complex)topology`;
                   `xc:gpsd_adele->complex`;
                   `IMAGE (sec:real->gpsd_adele)
                      (real_interval[min (&1) a,max (&1) b])`]
      IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN ANTS_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `subtopology euclideanreal {x | &0 < x}` THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY;
                      COMPACT_IN_EUCLIDEANREAL_INTERVAL] THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  EXISTS_TAC `m1 * m2:real` THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN
  X_GEN_TAC `z:gpsd_adele` THEN STRIP_TAC THEN
  ABBREV_TAC `r = idele_norm (k:A ring) (z:gpsd_adele)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `min (&1) a <= r /\ r <= max (&1) b` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_SQUARE_BAND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `v = ring_inv (adele_ring (k:A ring)) ((sec:real->gpsd_adele) r)` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) ((sec:real->gpsd_adele) r) /\
    ring_unit (adele_ring k) (v:gpsd_adele) /\
    ring_mul (adele_ring k) v (sec r) = ring_1 (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_norm (k:A ring) (v:gpsd_adele) * r = &1` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:gpsd_adele`; `(sec:real->gpsd_adele) r`]
      IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[GPSD_IDELE_NORM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_mul (adele_ring k) (z:gpsd_adele) v) /\
    idele_norm k (ring_mul (adele_ring k) z v) = &1 /\
    ring_mul (adele_ring k) (ring_mul (adele_ring k) z v)
      ((sec:real->gpsd_adele) r) = z`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `z1 = ring_mul (adele_ring (k:A ring)) (z:gpsd_adele) v` THEN
  STRIP_TAC THEN
  USE_THEN "cov" (MP_TAC o SPEC `z1:gpsd_adele`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (adele_map k (y0:A)) /\
    (xc:gpsd_adele->complex) (adele_map k y0) = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP] THEN
    USE_THEN "xprin" MATCH_MP_TAC THEN
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xc:gpsd_adele->complex) z =
    xc(ring_mul (adele_ring (k:A ring)) (adele_map k (y0:A)) z1) *
    xc((sec:real->gpsd_adele) r)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(xc:gpsd_adele->complex)
        (ring_mul (adele_ring (k:A ring)) (adele_map k (y0:A)) z1) =
      xc(adele_map k y0) * xc z1 /\
      xc(ring_mul (adele_ring k) z1 ((sec:real->gpsd_adele) r)) =
      xc z1 * xc(sec r)`
    MP_TAC THENL
     [CONJ_TAC THEN USE_THEN "xmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ACCEPT_TAC)];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over the fundamental domain of the ideles of a function that    *)
(* is bounded and supported in a band of the idele norm.                     *)
(* ------------------------------------------------------------------------- *)

let GPSD_OMEGA_BAND_BOUND = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc a b.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\ &0 < a
     ==> ?co. &0 <= co /\
              !gz mm.
                 measure_integrable (restrict_measure nuz omega)
                   (\z. xc z * gz z) /\
                 &0 <= mm /\
                 (!z. z IN omega ==> norm(gz z) <= mm) /\
                 (!z. z IN omega /\
                      ~(a <= idele_norm k z pow 2 /\
                        idele_norm k z pow 2 <= b)
                      ==> gz z = Cx(&0))
                 ==> norm(measure_integral (restrict_measure nuz omega)
                            (\z. xc z * gz z)) <= co * mm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`]
   GPSD_OMEGA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `a:real`; `b:real`] GPS_IDELE_BAND_FINITE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `cbd_measure_data (k:A ring) alpha beta s0 nuz
        (omega:gpsd_adele->bool)` THEN
    ASM_SIMP_TAC[cbd_measure_data];
    ALL_TAC] THEN
  ABBREV_TAC
   `bz = (omega:gpsd_adele->bool) INTER
         {z | a <= idele_norm (k:A ring) z pow 2 /\
              idele_norm k z pow 2 <= b}` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:gpsd_adele->complex`; `a:real`; `b:real`]
    GPSD_HECKE_BAND_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cx:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(&2 * cx) *
    measure_value (nuz:(gpsd_adele)measure_space) (bz:gpsd_adele->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`gz:gpsd_adele->complex`; `mm:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. if z IN omega then (xc:gpsd_adele->complex) z * gz z else vec 0) =
    (\z. if z IN bz then xc z * gz z else vec 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:gpsd_adele` THEN
    EXPAND_TAC "bz" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(z:gpsd_adele) IN omega` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `\z. (xc:gpsd_adele->complex) z * gz z`]
   MEASURE_INTEGRAL_RESTRICT_MEASURE_IF) THEN
  MP_TAC(ISPECL
   [`nuz:(gpsd_adele)measure_space`; `bz:gpsd_adele->bool`;
    `\z. (xc:gpsd_adele->complex) z * gz z`]
   MEASURE_INTEGRAL_RESTRICT_MEASURE_IF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`restrict_measure (nuz:(gpsd_adele)measure_space) bz`;
    `\z. (xc:gpsd_adele->complex) z * gz z`; `cx * mm:real`]
   MEASURE_INTEGRAL_NORM_BOUND) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  X_GEN_TAC `z:gpsd_adele` THEN EXPAND_TAC "bz" THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; COMPLEX_NORM_MUL] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* A continuous function with compact support is bounded.                    *)
(* ------------------------------------------------------------------------- *)

let GPSD_CC_BOUNDED = prove
 (`!(top:B topology) (f:B->complex).
     continuous_map (top,euclidean) f /\
     (?cpt. compact_in top cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
     ==> ?mf. &0 < mf /\ !x. norm(f x) <= mf`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:B->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`top:B topology`; `euclidean:(complex)topology`;
                 `f:B->complex`; `cpt:B->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `mf:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN cpt` THEN
  ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the rational translates of the box average is the integral   *)
(* over the adeles (in the association used by the slice estimate).          *)
(* ------------------------------------------------------------------------- *)

let GPSD_BOXAVG_USUM = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x y.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> family_sum (ring_carrier k)
           (\b. cbd_box_average k f x
                 (ring_matrix_mul (adele_ring k)
                   (ring_mat2 (ring_1(adele_ring k)) (adele_map k b)
                      (ring_0(adele_ring k)) (ring_1(adele_ring k))) y)) =
         Cx(inv(measure_value
                 (@m. haar_measure (ring_additive_group(adele_ring k))
                        (adele_topology k) m)
                 (adelic_box k
                   (@w. free_basis (integer_ring,ring_of_integers k)
                          (ring_of_int k)
                          (extension_degree (subfield_generated k {},k) I)
                          w)))) *
         measure_integral
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m)
           (\t. f(group_mul (general_linear_group(adele_ring k))
                   (group_mul (general_linear_group(adele_ring k))
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                   y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`measure_carrier:gpsd_adele measure_space
                    ->gpsd_adele->bool`,gpsd_ma_tm),
          `ring_carrier(adele_ring (k:A ring))`))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSD_HAAR_CARRIER; TOPSPACE_ADELE_TOPOLOGY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_ma_tm; gpsd_w0_tm;
                 `f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
                 `y:gpsd_adele^2^2`] ADELE_GL2_BOX_AVERAGE_USUM) THEN
  ASM_SIMP_TAC[GPSD_CSUPP_TREE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[cbd_box_average; GPSD_GLMUL] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:B->real^N) = measure_integral m g1`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:gpsd_adele` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[GROUP_INV; GPSD_UNIPOTENT_IN_GL]);;

(* ------------------------------------------------------------------------- *)
(* A factorizable test function is continuous with compact support (in the   *)
(* form with a compact set off which it vanishes).                           *)
(* ------------------------------------------------------------------------- *)

let GPSD_FACTORIZABLE_CC = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex).
     number_field k /\ is_factorizable_test_fn k f
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f /\
         (?cpt. compact_in
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  cpt /\
                !pt. ~(pt IN cpt) ==> f pt = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:gpsd_adele^2^2->bool` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `cpt:gpsd_adele^2^2->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `pt:gpsd_adele^2^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `(pt:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL
   [ASM_MESON_TAC[];
    UNDISCH_TAC
     `is_factorizable_test_fn (k:A ring) (f:gpsd_adele^2^2->complex)` THEN
    REWRITE_TAC[is_factorizable_test_fn] THEN ASM_SMT_TAC[]]);;

let GPSD_GL_ASSOC4 = prove
 (`!(r:A ring) (a:A^2^2) b c d.
     a IN group_carrier(general_linear_group r) /\
     b IN group_carrier(general_linear_group r) /\
     c IN group_carrier(general_linear_group r) /\
     d IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r (ring_matrix_mul r a (ring_matrix_mul r b c)) d =
         group_mul (general_linear_group r)
           (group_mul (general_linear_group r) a b)
           (ring_matrix_mul r c d)`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The term of a reduced rational matrix r in the regrouped difference of    *)
(* the kernel of f at (x,y) and the kernel of the box average at (1,y): it   *)
(* is the difference estimated by the slice estimate, at the point r y.      *)
(* ------------------------------------------------------------------------- *)

let GPSD_SLICE_TERM = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) t c u d1 d2 m.
     number_field k /\ is_factorizable_test_fn k f /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1
     ==> ?bd. !x (r:A^2^2) y.
           x IN siegel_union k t c u d1 d2 /\
           r IN group_carrier(general_linear_group k) /\
           y IN group_carrier(general_linear_group(adele_ring k))
           ==> norm(family_sum (ring_carrier k)
                     (\b. f(ring_matrix_mul (adele_ring k)
                             (ring_matrix_mul (adele_ring k)
                               (group_inv (general_linear_group(adele_ring k))
                                  x)
                               (ring_matrix_mul (adele_ring k)
                                 (ring_mat2 (ring_1(adele_ring k))
                                    (adele_map k b) (ring_0(adele_ring k))
                                    (ring_1(adele_ring k)))
                                 (ring_matrix_map (adele_map k) r))) y)) -
                    family_sum (ring_carrier k)
                     (\b. if ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k)
                                (group_inv (general_linear_group(adele_ring k))
                                  (group_id
                                    (general_linear_group(adele_ring k))))
                                (ring_matrix_mul (adele_ring k)
                                  (ring_mat2 (ring_1(adele_ring k))
                                     (adele_map k b) (ring_0(adele_ring k))
                                     (ring_1(adele_ring k)))
                                  (ring_matrix_map (adele_map k) r))) y IN
                             group_carrier(general_linear_group(adele_ring k))
                          then cbd_box_average k f x
                            (ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k)
                                (group_inv (general_linear_group(adele_ring k))
                                  (group_id
                                    (general_linear_group(adele_ring k))))
                                (ring_matrix_mul (adele_ring k)
                                  (ring_mat2 (ring_1(adele_ring k))
                                     (adele_map k b) (ring_0(adele_ring k))
                                     (ring_1(adele_ring k)))
                                  (ring_matrix_map (adele_map k) r))) y)
                          else Cx(&0))) *
               (&1 + adelic_height k x) rpow m <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_ma_tm; gpsd_w0_tm;
                 `f:gpsd_adele^2^2->complex`; `t:gpsd_adele^2^2->bool`;
                 `c:real`; `u:real`; `d1:real`; `d2:real`; `m:real`]
    GPS_SLICE_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  DISCH_THEN(LABEL_TAC "sl") THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `r:A^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_CC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                   `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (r:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) r)
      (y:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSD_GL2_MEMBERS; GPSD_GL_CLOSED]; ALL_TAC] THEN
  ABBREV_TAC
   `yr = ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_map (adele_map k) (r:A^2^2)) (y:gpsd_adele^2^2)` THEN
  REMOVE_THEN "sl" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `yr:gpsd_adele^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN BINOP_TAC THENL
   [MATCH_MP_TAC USUM_CONG_ON_SET THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN EXPAND_TAC "yr" THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GPSD_GL_ASSOC4 THEN
    ASM_SIMP_TAC[GROUP_INV; GPSD_UNIPOTENT_IN_GL; GPSD_ADELE_MAP_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `yr:gpsd_adele^2^2`]
    GPSD_BOXAVG_USUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC USUM_CONG_ON_SET THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_mat2 (ring_1(adele_ring (k:A ring))) (adele_map k (b:A))
       (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `ring_matrix_map (adele_map (k:A ring)) (r:A^2^2)`;
    `y:gpsd_adele^2^2`] GPSD_GL_ID_CANCEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GPSD_UNIPOTENT_IN_GL; GPSD_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GPSD_GL_CLOSED; GPSD_UNIPOTENT_IN_GL;
               GPSD_ADELE_MAP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The count of rational points again, now with the first point varying in   *)
(* a compact set together with the rational point.                           *)
(* ------------------------------------------------------------------------- *)

let GPSD_GL_QUOTIENT_TWO = prove
 (`!(r:A ring) (x:A^2^2) x' a b w.
     x IN group_carrier(general_linear_group r) /\
     x' IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     b IN group_carrier(general_linear_group r) /\
     w IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (ring_matrix_mul r (group_inv (general_linear_group r) x)
              (group_mul (general_linear_group r) a
                 (group_inv (general_linear_group r) b))) x' =
         ring_matrix_mul r
           (ring_matrix_mul r
              (ring_matrix_mul r (group_inv (general_linear_group r) x) a)
              w)
           (group_inv (general_linear_group r)
             (ring_matrix_mul r
               (ring_matrix_mul r (group_inv (general_linear_group r) x') b)
               w))`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

let GPSD_COUNT_COMPACT_UNION = prove
 (`!(k:A ring) (c1:gpsd_adele^2^2->bool) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
       c1 /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?n. !w.
           w IN group_carrier(general_linear_group(adele_ring k))
           ==> FINITE {q:A^2^2 |
                  q IN group_carrier(general_linear_group k) /\
                  ?x. x IN c1 /\
                      ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k)) x)
                          (ring_matrix_map (adele_map k) q)) w IN c} /\
               CARD {q:A^2^2 |
                  q IN group_carrier(general_linear_group k) /\
                  ?x. x IN c1 /\
                      ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k)
                          (group_inv (general_linear_group(adele_ring k)) x)
                          (ring_matrix_map (adele_map k) q)) w IN c} <= n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:gpsd_adele^2^2->bool`;
                 `c:gpsd_adele^2^2->bool`] GPSD_COMPACT_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c1:gpsd_adele^2^2->bool`; `c1:gpsd_adele^2^2->bool`;
    `{u:gpsd_adele^2^2 |
        ?a b. a IN c /\ b IN c /\
              u = ring_matrix_mul (adele_ring (k:A ring)) a
                    (group_inv (general_linear_group(adele_ring k)) b)}`]
    GPS_GLOBAL_POINTS_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    EXISTS_TAC (mk_comb(`CARD:((A^2^2)->bool)->num`,rand(concl th)))) THEN
  X_GEN_TAC `w:gpsd_adele^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_SUBSET_FINITE_QUOTIENTS THEN
  EXISTS_TAC `general_linear_group (k:A ring):(A^2^2)group` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:A^2^2`; `q0:A^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:gpsd_adele^2^2` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x':gpsd_adele^2^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (x':gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GPSK_COMPACT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MAP_EVERY EXISTS_TAC [`x:gpsd_adele^2^2`; `x':gpsd_adele^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_map (adele_map k) (q:A^2^2))) (w:gpsd_adele^2^2)`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x':gpsd_adele^2^2))
        (ring_matrix_map (adele_map k) (q0:A^2^2))) (w:gpsd_adele^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GPSD_IMG_MUL; GROUP_INV] THEN
  MATCH_MP_TAC GPSD_GL_QUOTIENT_TWO THEN
  ASM_SMT_TAC[GPSD_GL2_MEMBERS]);;

(* ------------------------------------------------------------------------- *)
(* The rational matrices q that contribute to the kernel of f at (x,y) or    *)
(* to the kernel of the box average at (1,y): x^-1 n(t) q y lies in the      *)
(* support of f for some adele t.                                            *)
(* ------------------------------------------------------------------------- *)

let GPSD_UNIPOTENT_INV_ACT = prove
 (`!(r:A ring) t (q:A^2^2).
     t IN ring_carrier r /\ q IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (group_inv (general_linear_group r)
              (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r))) q =
         ring_matrix_mul r
           (ring_mat2 (ring_1 r) (ring_neg r t) (ring_0 r) (ring_1 r)) q`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nt:A^2^2 = ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)` THEN
  SUBGOAL_THEN `(nt:A^2^2) IN group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "nt" THEN ASM_SIMP_TAC[GPSD_UNIPOTENT_IN_GL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_neg r (t:A)`; `t:A`;
    `ring_matrix_mul r (group_inv (general_linear_group r) (nt:A^2^2))
       (q:A^2^2)`]
   GPSD_UNIPOTENT_ACT) THEN
  ASM_SIMP_TAC[RING_NEG; GPSD_GL_CLOSED; GROUP_INV; RING_ADD_LNEG;
               GPSD_UNIPOTENT_ZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[GPSD_GLMUL] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]);;

let GPSD_KD_CONTRIB = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) cf.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (!pt. ~(pt IN cf) ==> f pt = Cx(&0))
     ==> !x y (q:A^2^2).
           x IN group_carrier(general_linear_group(adele_ring k)) /\
           y IN group_carrier(general_linear_group(adele_ring k)) /\
           q IN group_carrier(general_linear_group k) /\
           (~(f(ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) x)
                   (ring_matrix_map (adele_map k) q)) y) = Cx(&0)) \/
            ~(cbd_box_average k f x
                (ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k) q) y) = Cx(&0)))
           ==> ?t. t IN ring_carrier(adele_ring k) /\
                   ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k)
                       (group_inv (general_linear_group(adele_ring k)) x)
                       (ring_matrix_mul (adele_ring k)
                         (ring_mat2 (ring_1(adele_ring k)) t
                            (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                         (ring_matrix_map (adele_map k) q))) y IN cf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ka:gpsd_adele->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup")) o
   MATCH_MP GPSD_BOXAVG_SUPPORT) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GPSD_GL2_MEMBERS]; ALL_TAC] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `ring_0 (adele_ring (k:A ring))` THEN
    ASM_SIMP_TAC[RING_0; GPSD_UNIPOTENT_ZERO] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "sup" (MP_TAC o SPECL
   [`f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_map (adele_map k) (q:A^2^2)) (y:gpsd_adele^2^2)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:gpsd_adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:gpsd_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `compact_in (adele_topology (k:A ring)) ka` THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(adele_ring (k:A ring)))
      (ring_neg (adele_ring k) (t:gpsd_adele))
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_UNIPOTENT_IN_GL; RING_NEG]; ALL_TAC] THEN
  EXISTS_TAC `ring_neg (adele_ring (k:A ring)) (t:gpsd_adele)` THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_mul (adele_ring k)
          (ring_mat2 (ring_1(adele_ring k)) (ring_neg (adele_ring k) t)
             (ring_0(adele_ring k)) (ring_1(adele_ring k)))
          (ring_matrix_map (adele_map k) (q:A^2^2)))) (y:gpsd_adele^2^2) =
    ring_matrix_mul (adele_ring k)
      (group_inv (general_linear_group(adele_ring k)) x)
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k))
          (ring_mat2 (ring_1(adele_ring k)) t
             (ring_0(adele_ring k)) (ring_1(adele_ring k))))
        (ring_matrix_mul (adele_ring k)
           (ring_matrix_map (adele_map k) q) y))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GPSD_UNIPOTENT_INV_ACT; GPSD_GL_CLOSED] THEN
    REWRITE_TAC[GPSD_GLMUL] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bound of the product of the heights for a non-Borel rational matrix,  *)
(* with a unipotent matrix inserted (the height does not see it).            *)
(* ------------------------------------------------------------------------- *)

let GPSD_GL_CUSP_SHIFT = prove
 (`!(r:A ring) (x:A^2^2) n a y.
     x IN group_carrier(general_linear_group r) /\
     n IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (ring_matrix_mul r
             (group_inv (general_linear_group r)
               (ring_matrix_mul r (group_inv (general_linear_group r) n) x))
             a) y =
         ring_matrix_mul r
           (ring_matrix_mul r (group_inv (general_linear_group r) x)
              (ring_matrix_mul r n a)) y`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

let GPSD_KD_CUSP = prove
 (`!(k:A ring) (cf:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) cf
     ==> ?kap. &0 < kap /\
               !x y (q:A^2^2) t.
                  x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k)) /\
                  q IN group_carrier(general_linear_group k) /\
                  ~(q$2$1 = ring_0 k) /\ t IN ring_carrier(adele_ring k) /\
                  ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_matrix_mul (adele_ring k)
                        (ring_mat2 (ring_1(adele_ring k)) t
                           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                        (ring_matrix_map (adele_map k) q))) y IN cf
                  ==> adelic_height k x * adelic_height k y <= inv kap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cf:gpsd_adele^2^2->bool`] GPSD_HEIGHT_CUSP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `kap:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cusp")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nt:gpsd_adele^2^2 =
    ring_mat2 (ring_1(adele_ring (k:A ring))) t
      (ring_0(adele_ring k)) (ring_1(adele_ring k))` THEN
  SUBGOAL_THEN
   `(nt:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    ring_matrix_map (adele_map k) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nt" THEN ASM_SMT_TAC[GPSD_GL2_MEMBERS]; ALL_TAC] THEN
  ABBREV_TAC
   `x2 = ring_matrix_mul (adele_ring (k:A ring))
           (group_inv (general_linear_group(adele_ring k))
              (nt:gpsd_adele^2^2)) (x:gpsd_adele^2^2)` THEN
  SUBGOAL_THEN
   `(x2:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "x2" THEN ASM_SIMP_TAC[GPSD_GL_CLOSED; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adelic_height (k:A ring) (x2:gpsd_adele^2^2) = adelic_height k x`
  (LABEL_TAC "hx2") THENL
   [MP_TAC(SPEC `k:A ring` ADELIC_HEIGHT_UNIPOTENT_CENTRAL_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:gpsd_adele`; `x2:gpsd_adele^2^2`] o
      CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    EXPAND_TAC "x2" THEN REWRITE_TAC[GPSD_GLMUL] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "hx2" (SUBST1_TAC o SYM) THEN
  USE_THEN "cusp" MATCH_MP_TAC THEN EXISTS_TAC `q:A^2^2` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "x2" THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k))
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring k))
               (nt:gpsd_adele^2^2)) x))
        (ring_matrix_map (adele_map k) (q:A^2^2))) (y:gpsd_adele^2^2) =
    ring_matrix_mul (adele_ring k)
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) x)
        (ring_matrix_mul (adele_ring k) nt
           (ring_matrix_map (adele_map k) q))) y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GPSD_GL_CUSP_SHIFT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let GPSD_DECAY_ARITH = prove
 (`!a n0 s p q b.
     &0 <= a /\ &0 < p /\ &0 <= q /\ &0 <= b /\
     a <= n0 * (s / (p * p)) /\ q <= b * p
     ==> a * p * q <= n0 * s * b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * (p * p) <= n0 * s` ASSUME_TAC THENL
   [SUBGOAL_THEN `n0 * s = (n0 * (s / (p * p))) * (p * p)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(a * (p * p)) * b` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH
     `a * p * q <= (a * (p * p)) * b <=> (a * p) * q <= (a * p) * (b * p)`]
    THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The difference of the kernel of f at (x,y) and the kernel of the box      *)
(* average at (1,y), regrouped along the unipotent rational matrices: a      *)
(* finite sum over reduced matrices r, each r coming from a rational matrix  *)
(* q = n(b) r that contributes to one of the two kernels.                    *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD_REGROUP = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x y.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> ?ws. FINITE ws /\
              (!r. r IN ws
                   ==> r IN group_carrier(general_linear_group k) /\
                       ?(q:A^2^2) b.
                          q IN group_carrier(general_linear_group k) /\
                          b IN ring_carrier k /\
                          (~(f(ring_matrix_mul (adele_ring k)
                                (ring_matrix_mul (adele_ring k)
                                  (group_inv
                                    (general_linear_group(adele_ring k)) x)
                                  (ring_matrix_map (adele_map k) q)) y) =
                             Cx(&0)) \/
                           ~(cbd_box_average k f x
                               (ring_matrix_mul (adele_ring k)
                                  (ring_matrix_map (adele_map k) q) y) =
                             Cx(&0))) /\
                          r$2$1 = q$2$1 /\
                          (q$2$1 = ring_0 k ==> r$1$2 = ring_0 k) /\
                          q = ring_matrix_mul k
                                (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k))
                                r) /\
              adelic_kernel k f x y -
              adelic_kernel k
               (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
                    then cbd_box_average k f x g1 else Cx(&0))
               (group_id(general_linear_group(adele_ring k))) y =
              vsum ws
               (\r. family_sum (ring_carrier k)
                     (\b. f(ring_matrix_mul (adele_ring k)
                             (ring_matrix_mul (adele_ring k)
                               (group_inv (general_linear_group(adele_ring k))
                                  x)
                               (ring_matrix_mul (adele_ring k)
                                 (ring_mat2 (ring_1(adele_ring k))
                                    (adele_map k b) (ring_0(adele_ring k))
                                    (ring_1(adele_ring k)))
                                 (ring_matrix_map (adele_map k) r))) y)) -
                    family_sum (ring_carrier k)
                     (\b. if ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k)
                                (group_inv (general_linear_group(adele_ring k))
                                  (group_id
                                    (general_linear_group(adele_ring k))))
                                (ring_matrix_mul (adele_ring k)
                                  (ring_mat2 (ring_1(adele_ring k))
                                     (adele_map k b) (ring_0(adele_ring k))
                                     (ring_1(adele_ring k)))
                                  (ring_matrix_map (adele_map k) r))) y IN
                             group_carrier(general_linear_group(adele_ring k))
                          then cbd_box_average k f x
                            (ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k)
                                (group_inv (general_linear_group(adele_ring k))
                                  (group_id
                                    (general_linear_group(adele_ring k))))
                                (ring_matrix_mul (adele_ring k)
                                  (ring_mat2 (ring_1(adele_ring k))
                                     (adele_map k b) (ring_0(adele_ring k))
                                     (ring_1(adele_ring k)))
                                  (ring_matrix_map (adele_map k) r))) y)
                          else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `rho:A^2^2->A^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "p1") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "p4") (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "rg"))))) o MATCH_MP GPSD_REGROUP) THEN
  MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!q:A^2^2.
      q IN group_carrier(general_linear_group k)
      ==> (if ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k))
                   (group_id(general_linear_group(adele_ring k))))
                 (ring_matrix_map (adele_map k) q)) (y:gpsd_adele^2^2) IN
              group_carrier(general_linear_group(adele_ring k))
           then cbd_box_average k (f:gpsd_adele^2^2->complex) x
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k))
                   (group_id(general_linear_group(adele_ring k))))
                 (ring_matrix_map (adele_map k) q)) y)
           else Cx(&0)) =
          cbd_box_average k f x
            (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k) q) y)`
  (LABEL_TAC "hx") THENL
   [X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`;
      `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
      `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
      `y:gpsd_adele^2^2`] GPSD_GL_ID_CANCEL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[GPSD_GL_CLOSED];
    ALL_TAC] THEN
  ABBREV_TAC
   `uf = {q:A^2^2 |
            q IN group_carrier(general_linear_group k) /\
            ~((f:gpsd_adele^2^2->complex)
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) x)
                   (ring_matrix_map (adele_map k) q)) y) = Cx(&0))}` THEN
  ABBREV_TAC
   `uh = {q:A^2^2 |
            q IN group_carrier(general_linear_group k) /\
            ~(cbd_box_average k (f:gpsd_adele^2^2->complex) x
               (ring_matrix_mul (adele_ring k)
                  (ring_matrix_map (adele_map k) q) y) = Cx(&0))}` THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOXAVG_CC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `FINITE(uf:(A^2^2)->bool) /\ FINITE(uh:(A^2^2)->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "uf" THEN MATCH_MP_TAC GPSD_KERNEL_FINITE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
           then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
           else Cx(&0)`;
      `group_id(general_linear_group(adele_ring (k:A ring)))
       :gpsd_adele^2^2`;
      `y:gpsd_adele^2^2`] GPSD_KERNEL_FINITE) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[GROUP_ID] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    EXPAND_TAC "uh" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ws = IMAGE (rho:A^2^2->A^2^2) (uf UNION uh)` THEN
  SUBGOAL_THEN `FINITE(ws:(A^2^2)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ws" THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:A^2^2. r IN ws
              ==> r IN group_carrier(general_linear_group k) /\
                  (rho:A^2^2->A^2^2) r = r`
  (LABEL_TAC "wred") THENL
   [EXPAND_TAC "ws" THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_UNION] THEN
    MAP_EVERY EXPAND_TAC ["uf"; "uh"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN
    USE_THEN "p1" (MP_TAC o SPEC `q:A^2^2`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  EXISTS_TAC `ws:(A^2^2)->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "ws" THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_UNION] THEN
    X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:A^2^2) IN group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      MAP_EVERY EXPAND_TAC ["uf"; "uh"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "p1" (MP_TAC o SPEC `q:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC))))
    THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`q:A^2^2`; `b0:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      MAP_EVERY EXPAND_TAC ["uf"; "uh"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      CONJ_TAC THENL
       [DISCH_TAC THEN USE_THEN "p4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "rg" (MP_TAC o SPECL
   [`f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`;
    `ws:(A^2^2)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["ws"; "uf"] THEN
    REWRITE_TAC[IN_IMAGE; IN_UNION; IN_ELIM_THM] THEN
    EXISTS_TAC `q:A^2^2` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rg" (MP_TAC o SPECL
   [`\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
         else Cx(&0)`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`; `ws:(A^2^2)->bool`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID] THEN
    X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["ws"; "uh"] THEN
    REWRITE_TAC[IN_IMAGE; IN_UNION; IN_ELIM_THM] THEN
    EXISTS_TAC `q:A^2^2` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    USE_THEN "hx" (MP_TAC o SPEC `q:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[VSUM_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Where the product of the heights is large, the reduced matrices of the    *)
(* regrouped difference are diagonal and x^-1 n(t) r y meets the support of  *)
(* f for some adele t.                                                       *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD_BOREL_DIAG = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) cf.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
       cf /\
     (!pt. ~(pt IN cf) ==> f pt = Cx(&0))
     ==> ?kap. &0 < kap /\
           !x y (r:A^2^2) (q:A^2^2) b.
             x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k)) /\
             inv kap < adelic_height k x * adelic_height k y /\
             r IN group_carrier(general_linear_group k) /\
             q IN group_carrier(general_linear_group k) /\
             b IN ring_carrier k /\
             (~(f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k)) x)
                     (ring_matrix_map (adele_map k) q)) y) = Cx(&0)) \/
              ~(cbd_box_average k f x
                  (ring_matrix_mul (adele_ring k)
                     (ring_matrix_map (adele_map k) q) y) = Cx(&0))) /\
             r$2$1 = q$2$1 /\ (q$2$1 = ring_0 k ==> r$1$2 = ring_0 k) /\
             q = ring_matrix_mul k
                   (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) r
             ==> r$1$2 = ring_0 k /\ r$2$1 = ring_0 k /\
                 ?t. t IN ring_carrier(adele_ring k) /\
                     ring_matrix_mul (adele_ring k)
                       (ring_matrix_mul (adele_ring k)
                         (group_inv (general_linear_group(adele_ring k)) x)
                         (ring_matrix_mul (adele_ring k)
                           (ring_mat2 (ring_1(adele_ring k)) t
                              (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                           (ring_matrix_map (adele_map k) r))) y IN cf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cf:gpsd_adele^2^2->bool`] GPSD_KD_CUSP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `kap:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cusp")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ctr") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qeq" o SYM)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `cf:gpsd_adele^2^2->bool`] GPSD_KD_CONTRIB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`; `q:A^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:gpsd_adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(q:A^2^2)$2$1 = ring_0 k` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "cusp" (MP_TAC o SPECL
     [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`; `q:A^2^2`; `t0:gpsd_adele`])
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (r:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GPSD_GL2_MEMBERS]; ALL_TAC] THEN
  REMOVE_THEN "qeq" (SUBST_ALL_TAC o SYM) THEN
  EXISTS_TAC `ring_add (adele_ring (k:A ring)) t0 (adele_map k (b:A))` THEN
  ASM_SIMP_TAC[RING_ADD; GPSD_ADELE_MAP_CARRIER] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k))
         (ring_add (adele_ring k) t0 (adele_map k (b:A)))
         (ring_0(adele_ring k)) (ring_1(adele_ring k)))
      (ring_matrix_map (adele_map k) (r:A^2^2)) =
    ring_matrix_mul (adele_ring k)
      (ring_mat2 (ring_1(adele_ring k)) t0
         (ring_0(adele_ring k)) (ring_1(adele_ring k)))
      (ring_matrix_map (adele_map k)
        (ring_matrix_mul k
           (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) r))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GPSD_IMG_UNIPOTENT; GPSD_UNIPOTENT_ACT;
                 GPSD_ADELE_MAP_CARRIER];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise bound of the kernel difference where the product of the     *)
(* heights is large: only diagonal reduced matrices occur, their number is   *)
(* bounded, each term decays by the slice estimate, and the two heights are  *)
(* comparable.                                                               *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD_BOREL_CASE = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) t c u d1 d2 n.
     number_field k /\ is_factorizable_test_fn k f /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1
     ==> ?kap bd.
           &0 < kap /\
           !x y. x IN siegel_union k t c u d1 d2 /\
                 y IN group_carrier(general_linear_group(adele_ring k)) /\
                 inv kap < adelic_height k x * adelic_height k y
                 ==> norm(adelic_kernel k f x y -
                          adelic_kernel k
                           (\g1. if g1 IN group_carrier
                                         (general_linear_group(adele_ring k))
                                then cbd_box_average k f x g1 else Cx(&0))
                           (group_id(general_linear_group(adele_ring k))) y) *
                     (&1 + adelic_height k x) pow n *
                     (&1 + adelic_height k y) pow n <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_CC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> ASSUME_TAC th THEN
    X_CHOOSE_THEN `cf:gpsd_adele^2^2->bool` STRIP_ASSUME_TAC th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `cf:gpsd_adele^2^2->bool`] GPSD_KD_BOREL_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dg"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `cf:gpsd_adele^2^2->bool`] GPSD_HEIGHT_BOREL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap2:real` (X_CHOOSE_THEN `b2:real`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "borel"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `cf:gpsd_adele^2^2->bool`]
    GPS_DIAGONAL_COUNT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (LABEL_TAC "diag")) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`;
                 `d2:real`; `&(n * 2)`] GPSD_SLICE_TERM) THEN
  ASM_REWRITE_TAC[RPOW_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:real` (LABEL_TAC "slice")) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                 `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1) THEN
  MAP_EVERY EXISTS_TAC [`kap:real`; `&n0 * abs bs * (&1 + b2) pow n`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
    GPSD_KD_REGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:(A^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wsp")
     SUBST1_TAC))) THEN
  SUBGOAL_THEN
   `!r:A^2^2.
      r IN ws
      ==> r IN group_carrier(general_linear_group k) /\
          r$1$2 = ring_0 k /\ r$2$1 = ring_0 k /\
          ?t. t IN ring_carrier(adele_ring k) /\
              ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (group_inv (general_linear_group(adele_ring k))
                     (x:gpsd_adele^2^2))
                  (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) t
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_matrix_map (adele_map k) r))) y IN
              (cf:gpsd_adele^2^2->bool)`
  (LABEL_TAC "wd") THENL
   [X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "wsp" (MP_TAC o SPEC `r:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:A^2^2`
      (X_CHOOSE_THEN `b0:A` MP_TAC))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "dg" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`q:A^2^2`; `b0:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ws:(A^2^2)->bool = {}` THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES; NORM_0; REAL_MUL_LZERO] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `r0:A^2^2` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  USE_THEN "wd" (MP_TAC o SPEC `r0:A^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t1:gpsd_adele` STRIP_ASSUME_TAC)))) THEN
  USE_THEN "borel" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`; `r0:A^2^2`; `t1:gpsd_adele`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `&0 < adelic_height (k:A ring) (x:gpsd_adele^2^2) /\
    &0 < adelic_height k (y:gpsd_adele^2^2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ADELIC_HEIGHT_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (&1 + adelic_height (k:A ring) (x:gpsd_adele^2^2)) pow n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GPSD_DECAY_ARITH THEN REWRITE_TAC[NORM_POS_LE] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC;
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD(ws:(A^2^2)->bool)) *
    (abs bs /
     ((&1 + adelic_height (k:A ring) (x:gpsd_adele^2^2)) pow n *
      (&1 + adelic_height k x) pow n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN
    USE_THEN "slice" (MP_TAC o SPECL
     [`x:gpsd_adele^2^2`; `r:A^2^2`; `y:gpsd_adele^2^2`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_POW_POW; REAL_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]] THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN
  USE_THEN "diag" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LE_TRANS) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN USE_THEN "wd" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Crude bounds where the first point lies in a compact set: the kernel of f *)
(* and the kernel of its box average are bounded (bounded number of terms,   *)
(* each bounded).                                                            *)
(* ------------------------------------------------------------------------- *)

let GPSD_KF_COMPACT_BOUND = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) c1.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c1
     ==> ?bd. &0 <= bd /\
              !x y. x IN c1 /\
                    y IN group_carrier(general_linear_group(adele_ring k))
                    ==> norm(adelic_kernel k f x y) <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
      X_CHOOSE_THEN `cf:gpsd_adele^2^2->bool` STRIP_ASSUME_TAC th)
    ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(gpsd_adele^2^2)topology`;
    `f:gpsd_adele^2^2->complex`] GPSD_CC_BOUNDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mf:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:gpsd_adele^2^2->bool`;
                 `cf:gpsd_adele^2^2->bool`] GPSD_COUNT_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (LABEL_TAC "cnt")) THEN
  EXISTS_TAC `&n1 * mf` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GPSK_COMPACT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
    GPSD_KERNEL_VSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
    GPSD_KERNEL_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `uf = {q:A^2^2 |
            q IN group_carrier(general_linear_group k) /\
            ~((f:gpsd_adele^2^2->complex)
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) x)
                   (ring_matrix_map (adele_map k) q)) y) = Cx(&0))}` THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD(uf:(A^2^2)->bool)) * mf` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN
  USE_THEN "cnt" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LE_TRANS) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "uf" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

let GPSD_GL_SHIFT_ID = prove
 (`!(r:A ring) (x:A^2^2) n a y.
     x IN group_carrier(general_linear_group r) /\
     n IN group_carrier(general_linear_group r) /\
     a IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r
           (ring_matrix_mul r
             (group_inv (general_linear_group r)
               (group_mul (general_linear_group r)
                 (group_mul (general_linear_group r) n
                    (group_id (general_linear_group r))) x)) a) y =
         ring_matrix_mul r (group_inv (general_linear_group r) x)
           (ring_matrix_mul r (group_inv (general_linear_group r) n)
              (ring_matrix_mul r a y))`,
  REWRITE_TAC[GPSD_GLMUL] THEN GROUP_TAC);;

let GPSD_HX_ID = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) x y (q:A^2^2).
     number_field k /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     q IN group_carrier(general_linear_group k)
     ==> (if ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k))
                   (group_id(general_linear_group(adele_ring k))))
                 (ring_matrix_map (adele_map k) q)) y IN
              group_carrier(general_linear_group(adele_ring k))
          then cbd_box_average k f x
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k))
                   (group_id(general_linear_group(adele_ring k))))
                 (ring_matrix_map (adele_map k) q)) y)
          else Cx(&0)) =
         cbd_box_average k f x
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_map (adele_map k) q) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GPSD_GL2_MEMBERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
    `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
    `y:gpsd_adele^2^2`] GPSD_GL_ID_CANCEL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[GPSD_GL_CLOSED]);;

let GPSD_KH_COMPACT_BOUND = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) c1.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c1
     ==> ?bd. &0 <= bd /\
              !x y. x IN c1 /\
                    y IN group_carrier(general_linear_group(adele_ring k))
                    ==> norm(adelic_kernel k
                              (\g1. if g1 IN group_carrier
                                            (general_linear_group
                                              (adele_ring k))
                                   then cbd_box_average k f x g1
                                   else Cx(&0))
                              (group_id(general_linear_group(adele_ring k)))
                              y) <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
      X_CHOOSE_THEN `cf:gpsd_adele^2^2->bool` STRIP_ASSUME_TAC th)
    ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(gpsd_adele^2^2)topology`;
    `f:gpsd_adele^2^2->complex`] GPSD_CC_BOUNDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mf:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `mb:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bb")) o
   MATCH_MP GPSD_BOXAVG_BOUND) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ka:gpsd_adele->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup")) o
   MATCH_MP GPSD_BOXAVG_SUPPORT) THEN
  SUBGOAL_THEN
   `!t:gpsd_adele. t IN ka ==> t IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `compact_in (adele_topology (k:A ring)) ka` THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ka:gpsd_adele->bool`; `c1:gpsd_adele^2^2->bool`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`]
   ADELE_GL2_UNIPOTENT_TRANSLATES_COMPACT) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  ABBREV_TAC
   `c2 = {y:gpsd_adele^2^2 |
           ?t c. t IN ka /\ c IN c1 /\
                 y = group_mul (general_linear_group(adele_ring (k:A ring)))
                      (group_mul (general_linear_group(adele_ring k))
                        (ring_mat2 (ring_1(adele_ring k)) t
                           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                        (group_id(general_linear_group(adele_ring k)))) c}`
  THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c2:gpsd_adele^2^2->bool`;
                 `cf:gpsd_adele^2^2->bool`] GPSD_COUNT_COMPACT_UNION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n2:num` (LABEL_TAC "cnt")) THEN
  EXISTS_TAC `&n2 * (mb * mf)` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GPSK_COMPACT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOXAVG_CC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
         else Cx(&0)`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`] GPSD_KERNEL_VSUM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
         else Cx(&0)`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`] GPSD_KERNEL_FINITE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  W(fun (asl,w) -> ABBREV_TAC(mk_eq(`uh:(A^2^2)->bool`,rand(lhand w)))) THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD(uh:(A^2^2)->bool)) * (mb * mf)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "bb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]] THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN
  USE_THEN "cnt" (MP_TAC o SPEC `y:gpsd_adele^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LE_TRANS) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "uh" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GPSD_HX_ID] THEN DISCH_TAC THEN
  USE_THEN "sup" (MP_TAC o SPECL
   [`f:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_map (adele_map k) (q:A^2^2)) (y:gpsd_adele^2^2)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:gpsd_adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele)
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSD_GL2_MEMBERS]; ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (group_mul (general_linear_group(adele_ring k))
        (ring_mat2 (ring_1(adele_ring k)) (t:gpsd_adele)
           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
        (group_id(general_linear_group(adele_ring k))))
      (x:gpsd_adele^2^2)` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "c2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`t:gpsd_adele`; `x:gpsd_adele^2^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `x:gpsd_adele^2^2`;
    `ring_mat2 (ring_1(adele_ring (k:A ring))) (t:gpsd_adele)
       (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
    `y:gpsd_adele^2^2`] GPSD_GL_SHIFT_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise bound of the kernel difference where the product of the     *)
(* heights is bounded (and the second height is bounded below): the first    *)
(* point then lies in a compact set and both heights are bounded.            *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD_COMPACT_CASE = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) t c u d1 d2 n kl eb.
     number_field k /\ is_factorizable_test_fn k f /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1 /\ &0 < kl
     ==> ?bd. !x y.
           x IN siegel_union k t c u d1 d2 /\
           y IN group_carrier(general_linear_group(adele_ring k)) /\
           kl <= adelic_height k y /\
           adelic_height k x * adelic_height k y <= eb
           ==> norm(adelic_kernel k f x y -
                    adelic_kernel k
                     (\g1. if g1 IN group_carrier
                                   (general_linear_group(adele_ring k))
                          then cbd_box_average k f x g1 else Cx(&0))
                     (group_id(general_linear_group(adele_ring k))) y) *
               (&1 + adelic_height k x) pow n *
               (&1 + adelic_height k y) pow n <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_CC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                 `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[SUBSET])
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ks:real` STRIP_ASSUME_TAC)
     (MP_TAC o SPEC `eb / kl`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:gpsd_adele^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `c1:gpsd_adele^2^2->bool`] GPSD_KF_COMPACT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bf"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `c1:gpsd_adele^2^2->bool`] GPSD_KH_COMPACT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bh:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bh"))) THEN
  EXISTS_TAC `(bf + bh) * (&1 + eb / kl) pow n * (&1 + eb / ks) pow n` THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < adelic_height (k:A ring) (x:gpsd_adele^2^2) /\
    &0 < adelic_height k (y:gpsd_adele^2^2) /\
    ks <= adelic_height k x`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ADELIC_HEIGHT_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adelic_height (k:A ring) (x:gpsd_adele^2^2) <= eb / kl /\
    adelic_height k (y:gpsd_adele^2^2) <= eb / ks`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN CONJ_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `adelic_height (k:A ring) (x:gpsd_adele^2^2) *
      adelic_height k (y:gpsd_adele^2^2)` THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:gpsd_adele^2^2) IN c1` ASSUME_TAC THENL
   [USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) <= p /\ norm(b) <= q ==> norm(a - b) <= p + q`) THEN
    CONJ_TAC THENL
     [USE_THEN "bf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "bh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise bound of the kernel difference: x in a Siegel union, the    *)
(* height of y bounded below.                                                *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD_POINTWISE = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex) t c u d1 d2 n kl.
     number_field k /\ is_factorizable_test_fn k f /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1 /\ &0 < kl
     ==> ?bd. &0 <= bd /\
              !x y.
                x IN siegel_union k t c u d1 d2 /\
                y IN group_carrier(general_linear_group(adele_ring k)) /\
                kl <= adelic_height k y
                ==> norm(adelic_kernel k f x y -
                         adelic_kernel k
                          (\g1. if g1 IN group_carrier
                                        (general_linear_group(adele_ring k))
                               then cbd_box_average k f x g1 else Cx(&0))
                          (group_id(general_linear_group(adele_ring k))) y) *
                    (&1 + adelic_height k x) pow n *
                    (&1 + adelic_height k y) pow n <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`;
                 `d2:real`; `n:num`] GPSD_KD_BOREL_CASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real` (X_CHOOSE_THEN `ba:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ca")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`;
                 `d2:real`; `n:num`; `kl:real`; `inv kap:real`]
    GPSD_KD_COMPACT_CASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bc:real` (LABEL_TAC "cb")) THEN
  EXISTS_TAC `abs ba + abs bc` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `inv kap < adelic_height (k:A ring) (x:gpsd_adele^2^2) *
              adelic_height k (y:gpsd_adele^2^2)`
  THENL
   [USE_THEN "ca" (MP_TAC o SPECL
     [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);
    USE_THEN "cb" (MP_TAC o SPECL
     [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC])]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant is bounded above and below by positive  *)
(* constants on a compact set.                                               *)
(* ------------------------------------------------------------------------- *)

let GPSD_NU_COMPACT_UPPER = prove
 (`!(k:A ring) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?b. &0 < b /\
             !x. x IN c
                 ==> idele_norm k (ring_matrix_det (adele_ring k) x) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(gpsd_adele^2^2)topology`;
    `euclideanreal`;
    `\x:gpsd_adele^2^2.
        idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x)`;
    `c:gpsd_adele^2^2->bool`] IMAGE_COMPACT_IN) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET] THEN
  REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL; MBOUNDED_REAL_EUCLIDEAN_METRIC;
              REAL_BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MESON_TAC[REAL_ARITH `abs x <= b ==> x <= b`]);;

let GPSD_NU_COMPACT_BAND = prove
 (`!(k:A ring) (c:gpsd_adele^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
     ==> ?al bl.
           &0 < al /\
           !x. x IN c
               ==> al <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                   idele_norm k (ring_matrix_det (adele_ring k) x) <= bl`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GPSD_TOPGROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:gpsd_adele^2^2->bool`]
    GPSD_NU_COMPACT_UPPER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `IMAGE (\x:gpsd_adele^2^2.
              group_inv (general_linear_group(adele_ring (k:A ring))) x)
           c`] GPSD_NU_COMPACT_UPPER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsd_adele^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`inv b2:real`; `b1:real`] THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
  X_GEN_TAC `x:gpsd_adele^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[GPSK_COMPACT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (x:gpsd_adele^2^2)) /\
    inv(idele_norm k (ring_matrix_det (adele_ring k) x)) <= b2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_NU) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:gpsd_adele^2^2` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Where the kernel difference does not vanish, the idele norms of the       *)
(* determinants of the two points are comparable.                            *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD_SUPPORT = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex).
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
     ==> ?al bl.
           &0 < al /\
           !x y.
             x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(adelic_kernel k f x y -
               adelic_kernel k
                (\g1. if g1 IN
                          group_carrier(general_linear_group(adele_ring k))
                     then cbd_box_average k f x g1 else Cx(&0))
                (group_id(general_linear_group(adele_ring k))) y = Cx(&0))
             ==> al * idele_norm k (ring_matrix_det (adele_ring k) x) <=
                 idele_norm k (ring_matrix_det (adele_ring k) y) /\
                 idele_norm k (ring_matrix_det (adele_ring k) y) <=
                 bl * idele_norm k (ring_matrix_det (adele_ring k) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> ASSUME_TAC th THEN
      X_CHOOSE_THEN `cf:gpsd_adele^2^2->bool` STRIP_ASSUME_TAC th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `cf:gpsd_adele^2^2->bool`]
    GPSD_NU_COMPACT_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `al:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bl:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "band")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
    GPSD_KD_REGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:(A^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wsp")
     SUBST1_TAC))) THEN
  ASM_CASES_TAC `ws:(A^2^2)->bool = {}` THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]; ALL_TAC] THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `r:A^2^2` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  USE_THEN "wsp" (MP_TAC o SPEC `r:A^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` (X_CHOOSE_THEN `b0:A` MP_TAC) o
    CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ctr") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `cf:gpsd_adele^2^2->bool`] GPSD_KD_CONTRIB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`; `q:A^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:gpsd_adele` STRIP_ASSUME_TAC) THEN
  USE_THEN "band" (MP_TAC o SPEC
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_mul (adele_ring k)
          (ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
             (ring_0(adele_ring k)) (ring_1(adele_ring k)))
          (ring_matrix_map (adele_map k) (q:A^2^2)))) (y:gpsd_adele^2^2)`)
  THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` GPSD_NU) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
   (LABEL_TAC "pos") (CONJUNCTS_THEN2 (LABEL_TAC "one")
     (CONJUNCTS_THEN2 (LABEL_TAC "uni") (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN
    ASM_SIMP_TAC[GROUP_INV; GPSD_UNIPOTENT_IN_GL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
         (ring_0(adele_ring k)) (ring_1(adele_ring k)))
      (ring_matrix_map (adele_map k) (q:A^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
      (ring_matrix_mul (adele_ring k)
        (ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
        (ring_matrix_map (adele_map k) (q:A^2^2))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring)
      (ring_matrix_det (adele_ring k)
        (ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring k))
               (x:gpsd_adele^2^2))
            (ring_matrix_mul (adele_ring k)
              (ring_mat2 (ring_1(adele_ring k)) (t0:gpsd_adele)
                 (ring_0(adele_ring k)) (ring_1(adele_ring k)))
              (ring_matrix_map (adele_map k) (q:A^2^2))))
          (y:gpsd_adele^2^2))) =
    idele_norm k (ring_matrix_det (adele_ring k) y) /
    idele_norm k (ring_matrix_det (adele_ring k) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID] THEN
    REWRITE_TAC[real_div; REAL_MUL_AC];
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The difference of the kernel with central character and its constant      *)
(* term is the integral over the fundamental domain of the ideles of the     *)
(* character times the kernel difference at the scaled second point.         *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD_INTEGRAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex) x y.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable (restrict_measure nuz omega)
          (\z. xc z *
               (adelic_kernel k f x
                 (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z) y) -
                adelic_kernel k
                 (\g1. if g1 IN group_carrier
                               (general_linear_group(adele_ring k))
                      then cbd_box_average k f x g1 else Cx(&0))
                 (group_id(general_linear_group(adele_ring k)))
                 (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z) y))) /\
         cbd_kernel k nuz omega xc f x y -
         cbd_kernel_const k nuz omega xc f x y =
         measure_integral (restrict_measure nuz omega)
          (\z. xc z *
               (adelic_kernel k f x
                 (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z) y) -
                adelic_kernel k
                 (\g1. if g1 IN group_carrier
                               (general_linear_group(adele_ring k))
                      then cbd_box_average k f x g1 else Cx(&0))
                 (group_id(general_linear_group(adele_ring k)))
                 (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z) y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
   GPSD_KERNEL_CONST_AS_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[cbd_kernel; COMPLEX_SUB_LDISTRIB] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOXAVG_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] GPS_KERNEL_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`;
    `\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
         else Cx(&0)`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`] GPS_KERNEL_INTEGRABLE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure (nuz:(gpsd_adele)measure_space) omega`;
    `\z. (xc:gpsd_adele->complex) z *
         adelic_kernel (k:A ring) (f:gpsd_adele^2^2->complex) x
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) (y:gpsd_adele^2^2))`;
    `\z. (xc:gpsd_adele->complex) z *
         adelic_kernel (k:A ring)
          (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
               then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
               else Cx(&0))
          (group_id(general_linear_group(adele_ring k)))
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) (y:gpsd_adele^2^2))`]
   MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The band of the idele norm of z in which the kernel difference at the     *)
(* scaled point can be nonzero; the scaled point.                            *)
(* ------------------------------------------------------------------------- *)

let GPSD_BAND_ARITH = prove
 (`!al bl a1 b1 a2 b2 vx vy w.
     &0 < al /\ &0 < a1 /\ &0 < a2 /\ a1 <= vx /\ vx <= b1 /\
     a2 <= vy /\ vy <= b2 /\ &0 <= w /\
     al * vx <= w * vy /\ w * vy <= bl * vx
     ==> (al * a1) / (abs b2 + &1) <= w /\ w <= (bl * b1) / a2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < vx /\ &0 < vy /\ &0 < abs b2 + &1 /\ vy <= abs b2 + &1`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bl` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN TRANS_TAC REAL_LTE_TRANS `al:real` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`al:real`; `bl:real`; `vx:real`] REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `al * vx:real` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS `w * vy:real` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL];
    TRANS_TAC REAL_LE_TRANS `w * vy:real` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL] THEN
    TRANS_TAC REAL_LE_TRANS `bl * vx:real` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL]]);;

let GPSD_SCALED_POINT = prove
 (`!(k:A ring) (y:gpsd_adele^2^2) z.
     number_field k /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     ring_unit (adele_ring k) z
     ==> ring_matrix_mul (adele_ring k)
           (ring_matrix_scalar (adele_ring k) z) y IN
         group_carrier(general_linear_group(adele_ring k)) /\
         adelic_height k
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) z) y) =
         adelic_height k y /\
         idele_norm k (ring_matrix_det (adele_ring k)
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) z) y)) =
         idele_norm k z pow 2 *
         idele_norm k (ring_matrix_det (adele_ring k) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring (k:A ring)) (z:gpsd_adele) IN
    group_carrier(general_linear_group(adele_ring k):(gpsd_adele^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GPSD_GL_CLOSED] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `k:A ring` ADELIC_HEIGHT_UNIPOTENT_CENTRAL_MUL) THEN
    ASM_SIMP_TAC[];
    MP_TAC(SPEC `k:A ring` GPSD_NU) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The key estimate for one factorizable test function and a natural         *)
(* exponent: the pointwise bound of the kernel difference, integrated over   *)
(* the band of the fundamental domain of the ideles where it lives.          *)
(* ------------------------------------------------------------------------- *)

let GPSD_DECAY_FACTORIZABLE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex)
    t c u d1 d2 t' c' u' d1' d2' n.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\ is_factorizable_test_fn k f /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1 /\
     FINITE t' /\
     t' SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c' /\ &0 < d1'
     ==> ?bd. &0 <= bd /\
              !x y.
                x IN siegel_union k t c u d1 d2 /\
                y IN siegel_union k t' c' u' d1' d2'
                ==> norm(cbd_kernel k nuz omega xc f x y -
                         cbd_kernel_const k nuz omega xc f x y) *
                    (&1 + adelic_height k x) pow n *
                    (&1 + adelic_height k y) pow n <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_CC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                 `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "sx" o REWRITE_RULE[SUBSET] o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `t':gpsd_adele^2^2->bool`; `c':real`; `u':real`;
                 `d1':real`; `d2':real`] GPSD_SIEGEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sy" o REWRITE_RULE[SUBSET])
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `kl:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy")))
     (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                 `d1:real`; `d2:real`] GPSD_SIEGEL_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `b1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dx")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `t':gpsd_adele^2^2->bool`; `c':real`; `u':real`;
                 `d1':real`; `d2':real`] GPSD_SIEGEL_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:real` (X_CHOOSE_THEN `b2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dy")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_KD_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:real` (X_CHOOSE_THEN `bl:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`;
                 `d2:real`; `n:num`; `kl:real`] GPSD_KD_POINTWISE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bp:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pw"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `(al * a1) / (abs b2 + &1)`;
    `(bl * b1) / a2`] GPSD_OMEGA_BAND_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_LT_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `co:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "om"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`]
   GPSD_OMEGA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ou" o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `co * bp:real` THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (y:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] GPSD_KD_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `&0 < adelic_height (k:A ring) (x:gpsd_adele^2^2) /\
    &0 < adelic_height k (y:gpsd_adele^2^2) /\
    kl <= adelic_height k y`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ADELIC_HEIGHT_POS]; ALL_TAC] THEN
  ABBREV_TAC
   `pq = (&1 + adelic_height (k:A ring) (x:gpsd_adele^2^2)) pow n *
         (&1 + adelic_height k (y:gpsd_adele^2^2)) pow n` THEN
  SUBGOAL_THEN `&0 < pq` ASSUME_TAC THENL
   [EXPAND_TAC "pq" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "om" (MP_TAC o SPECL
   [`\z. adelic_kernel (k:A ring) (f:gpsd_adele^2^2->complex) x
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) (y:gpsd_adele^2^2)) -
         adelic_kernel k
          (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
               then cbd_box_average k f x g1 else Cx(&0))
          (group_id(general_linear_group(adele_ring k)))
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) y)`;
    `bp / pq:real`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `(co * bp / pq) * pq` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < pq` THEN
      CONV_TAC REAL_FIELD]] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:gpsd_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:gpsd_adele^2^2`; `z:gpsd_adele`]
      GPSD_SCALED_POINT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    USE_THEN "pw" (MP_TAC o SPECL
     [`x:gpsd_adele^2^2`;
      `ring_matrix_mul (adele_ring (k:A ring))
         (ring_matrix_scalar (adele_ring k) (z:gpsd_adele))
         (y:gpsd_adele^2^2)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:gpsd_adele` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:gpsd_adele^2^2`; `z:gpsd_adele`]
    GPSD_SCALED_POINT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  USE_THEN "supp" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_scalar (adele_ring k) (z:gpsd_adele))
       (y:gpsd_adele^2^2)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GPSD_BAND_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`idele_norm (k:A ring)
       (ring_matrix_det (adele_ring k) (x:gpsd_adele^2^2))`;
    `idele_norm (k:A ring)
       (ring_matrix_det (adele_ring k) (y:gpsd_adele^2^2))`] THEN
  ASM_SIMP_TAC[REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of test functions: the box average and the constant term of   *)
(* the kernel are additive.                                                  *)
(* ------------------------------------------------------------------------- *)

let GPSD_BOXAVG_VSUM = prove
 (`!(k:A ring) (m:num) (fj:num->gpsd_adele^2^2->complex) x y.
     number_field k /\
     (!j. j < m
          ==> continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                euclidean) (fj j)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_box_average k (\r. vsum {j | j < m} (\j. fj j r)) x y =
         vsum {j | j < m} (\j. cbd_box_average k (fj j) x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[cbd_box_average] THEN
  MP_TAC(ISPECL
   [gpsd_nb_tm;
    `\(j:num) (t:gpsd_adele).
        (fj:num->gpsd_adele^2^2->complex) j
          (ring_matrix_mul (adele_ring (k:A ring))
            (group_inv (general_linear_group(adele_ring k))
               (x:gpsd_adele^2^2))
            (ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring k))
                (ring_mat2 (ring_1(adele_ring k)) t
                   (ring_0(adele_ring k)) (ring_1(adele_ring k))))
              (y:gpsd_adele^2^2)))`;
    `{j:num | j < m}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; gpsd_ma_tm; gpsd_w0_tm; gpsd_nb_tm;
                   `(fj:num->gpsd_adele^2^2->complex) j`;
                   `x:gpsd_adele^2^2`] GPSD_BOX_GENERIC) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:gpsd_adele^2^2` o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

let GPSD_KERNEL_CONST_VSUM = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (m:num)
    (fj:num->gpsd_adele^2^2->complex) x y.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     (!j. j < m
          ==> continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                euclidean) (fj j) /\
              (?cpt. compact_in
                      (general_linear_topology (adele_ring k)
                         (adele_topology k)) cpt /\
                     !pt. ~(pt IN cpt) ==> fj j pt = Cx(&0))) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_kernel_const k nuz omega xc
           (\r. vsum {j | j < m} (\j. fj j r)) x y =
         vsum {j | j < m} (\j. cbd_kernel_const k nuz omega xc (fj j) x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fj")
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`] GPSD_KERNEL_CONST_AS_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `(\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then cbd_box_average k
               (\r. vsum {j | j < m}
                      (\j. (fj:num->gpsd_adele^2^2->complex) j r)) x g1
         else Cx(&0)) =
    (\r. vsum {j | j < m}
          (\j. if r IN group_carrier(general_linear_group(adele_ring k))
               then cbd_box_average k (fj j) x r else Cx(&0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g0:gpsd_adele^2^2` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC GPSD_BOXAVG_VSUM THEN ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `m:num`;
    `\(j:num) g1.
        if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        then cbd_box_average k ((fj:num->gpsd_adele^2^2->complex) j) x g1
        else Cx(&0)`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`] GPS_KERNEL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GPSD_BOXAVG_CC THEN ASM_SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let GPSD_VSUM_BOUND_WEIGHT = prove
 (`!(s:B->bool) (f:B->complex) b p.
     FINITE s /\ &0 <= p /\ (!j. j IN s ==> norm(f j) * p <= b j)
     ==> norm(vsum s f) * p <= sum s b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum s (\j:B. norm((f:B->complex) j)) * p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[VSUM_NORM];
    REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The key estimate for finite sums of factorizable test functions, with a   *)
(* natural exponent.                                                         *)
(* ------------------------------------------------------------------------- *)

let GPSD_DECAY_SUM_POW = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (m:num)
    (fj:num->gpsd_adele^2^2->complex) t c u d1 d2 t' c' u' d1' d2' n.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1 /\
     FINITE t' /\
     t' SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c' /\ &0 < d1'
     ==> ?bd. !x y.
           x IN siegel_union k t c u d1 d2 /\
           y IN siegel_union k t' c' u' d1' d2'
           ==> norm(cbd_kernel k nuz omega xc
                      (\r. vsum {j | j < m} (\j. fj j r)) x y -
                    cbd_kernel_const k nuz omega xc
                      (\r. vsum {j | j < m} (\j. fj j r)) x y) *
               (&1 + adelic_height k x) pow n *
               (&1 + adelic_height k y) pow n <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?bf. !j. j < m
             ==> !x y. x IN siegel_union (k:A ring) t c u d1 d2 /\
                       y IN siegel_union k t' c' u' d1' d2'
                       ==> norm(cbd_kernel k nuz omega xc
                                  ((fj:num->gpsd_adele^2^2->complex) j) x y -
                                cbd_kernel_const k nuz omega xc (fj j) x y) *
                           (&1 + adelic_height k x) pow n *
                           (&1 + adelic_height k y) pow n <= bf j`
  (X_CHOOSE_THEN `bf:num->real` (LABEL_TAC "bf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
      `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
      `xc:gpsd_adele->complex`; `(fj:num->gpsd_adele^2^2->complex) j`;
      `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
      `t':gpsd_adele^2^2->bool`; `c':real`; `u':real`; `d1':real`;
      `d2':real`; `n:num`] GPSD_DECAY_FACTORIZABLE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` (ASSUME_TAC o CONJUNCT2)) THEN
    EXISTS_TAC `b:real` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `sum {j:num | j < m} bf` THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (y:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                   `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `t':gpsd_adele^2^2->bool`; `c':real`;
                   `u':real`; `d1':real`; `d2':real`] GPSD_SIEGEL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> continuous_map
             (general_linear_topology (adele_ring (k:A ring))
                (adele_topology k),euclidean)
             ((fj:num->gpsd_adele^2^2->complex) j) /\
            (?cpt. compact_in
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) cpt /\
                   !pt. ~(pt IN cpt) ==> fj j pt = Cx(&0))`
  (LABEL_TAC "cc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(fj:num->gpsd_adele^2^2->complex) j`]
      GPSD_FACTORIZABLE_CC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `m:num`;
    `fj:num->gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`] GPS_KERNEL_VSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `m:num`;
    `fj:num->gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`] GPSD_KERNEL_CONST_VSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC GPSD_VSUM_BOUND_WEIGHT THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_POW_LE THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < h ==> &0 <= &1 + h`) THEN
    ASM_SIMP_TAC[ADELIC_HEIGHT_POS];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_KERNEL_DECAY (the key estimate): the kernel minus its constant term   *)
(* decays faster than any power of the heights on Siegel unions in both      *)
(* variables.                                                                *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_DECAY = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex)
    t c u d1 d2 t' c' u' d1' d2' m.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
                   f = (\x. vsum {j | j < m} (\j. fj j x))) /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1 /\
     FINITE t' /\
     t' SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c' /\ &0 < d1'
     ==> ?bd. !x y.
           x IN siegel_union k t c u d1 d2 /\
           y IN siegel_union k t' c' u' d1' d2'
           ==> norm((cbd_kernel k nuz omega xc f x y) -
                    (cbd_kernel_const k nuz omega xc f x y)) *
               (&1 + adelic_height k x) rpow m *
               (&1 + adelic_height k y) rpow m <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))))
  THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:num`
   (X_CHOOSE_THEN `fj:num->gpsd_adele^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  X_CHOOSE_TAC `nx:num` (SPEC `m:real` REAL_ARCH_SIMPLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `mm:num`;
    `fj:num->gpsd_adele^2^2->complex`;
    `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `t':gpsd_adele^2^2->bool`; `c':real`; `u':real`; `d1':real`;
    `d2':real`; `nx:num`] GPSD_DECAY_SUM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < adelic_height (k:A ring) (x:gpsd_adele^2^2) /\
    &0 < adelic_height k (y:gpsd_adele^2^2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ADELIC_HEIGHT_POS THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                   `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `t':gpsd_adele^2^2->bool`; `c':real`;
                   `u':real`; `d1':real`; `d2':real`] GPSD_SIEGEL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
    ASM_REAL_ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* A finite sum of continuous functions with compact support is continuous   *)
(* with compact support.                                                     *)
(* ------------------------------------------------------------------------- *)

let GPSD_VSUM_CC = prove
 (`!(top:B topology) (m:num) (fj:num->B->complex).
     (!j. j < m
          ==> continuous_map (top,euclidean) (fj j) /\
              (?cpt. compact_in top cpt /\
                     !pt. ~(pt IN cpt) ==> fj j pt = Cx(&0)))
     ==> continuous_map (top,euclidean)
           (\x. vsum {j | j < m} (\j. fj j x)) /\
         (?cpt. compact_in top cpt /\
                !pt. ~(pt IN cpt)
                     ==> vsum {j | j < m} (\j. fj j pt) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `cj:num->B->bool`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`top:B topology`; `{j:num | j < m}`;
      `\(x:B) (j:num). (fj:num->B->complex) j x`] CONTINUOUS_MAP_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `UNIONS (IMAGE (cj:num->B->bool) {j | j < m})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `pt:B` THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
    ASM_MESON_TAC[]]);;

(* A finite sum of factorizable test functions is continuous with compact    *)
(* support.                                                                  *)

let GPSD_FACTORIZABLE_SUM_CC = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex).
     number_field k /\
     (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
                   f = (\x. vsum {j | j < m} (\j. fj j x)))
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f /\
         (?cpt. compact_in
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  cpt /\
                !pt. ~(pt IN cpt) ==> f pt = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `mm:num` (X_CHOOSE_THEN `fj:num->gpsd_adele^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC GPSD_VSUM_CC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC GPSD_FACTORIZABLE_CC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GPS_KERNEL_BAND_BOUND: for an annihilated test function the kernel is     *)
(* bounded on a band of the determinant in both variables (finitely many     *)
(* Siegel sets cover the band modulo rational points; there the kernel       *)
(* is its own cuspidal part, which is bounded).                              *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_BAND_BOUND = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc a (f:gpsd_adele^2^2->complex)
    a1 b1.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
                   f = (\x. vsum {j | j < m} (\j. fj j x))) /\
     cbd_annihilated_by k a f /\ &0 < a1
     ==> ?bd. !x y.
           x IN group_carrier(general_linear_group(adele_ring k)) /\
           y IN group_carrier(general_linear_group(adele_ring k)) /\
           a1 <= (idele_norm k (ring_matrix_det (adele_ring k) x)) /\
           (idele_norm k (ring_matrix_det (adele_ring k) x)) <= b1 /\
           a1 <= (idele_norm k (ring_matrix_det (adele_ring k) y)) /\
           (idele_norm k (ring_matrix_det (adele_ring k) y)) <= b1
           ==> norm((cbd_kernel k nuz omega xc f x y)) <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sum")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t0:gpsd_adele^2^2->bool`
   (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `u:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`&1`; `&2`])))))) o
   MATCH_MP CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `u:real`; `&1`; `&2`;
    `t0:gpsd_adele^2^2->bool`; `a1:real`; `b1:real`]
   CENTRE_CUT_SIEGEL_SET_SLAB_COVER) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:gpsd_adele^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cov")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `t1:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `&1`; `&2`;
    `t1:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `&1`; `&2`; `&0`]
   GPS_KERNEL_DECAY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  USE_THEN "cov" (MP_TAC o SPEC `x:gpsd_adele^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qx:A^2^2` STRIP_ASSUME_TAC) THEN
  USE_THEN "cov" (MP_TAC o SPEC `y:gpsd_adele^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qy:A^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qx:A^2^2)) (x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k) (qy:A^2^2)) (y:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN
    ASM_SIMP_TAC[GPSD_GL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] GPS_KERNEL_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `qx:A^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qx:A^2^2)) (x:gpsd_adele^2^2)`;
    `y:gpsd_adele^2^2`] GPS_KERNEL_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `qy:A^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  USE_THEN "bd" (MP_TAC o SPECL
   [`ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qx:A^2^2)) (x:gpsd_adele^2^2)`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qy:A^2^2)) (y:gpsd_adele^2^2)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[siegel_union; SIMPLE_IMAGE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `a:A`; `f:gpsd_adele^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qx:A^2^2)) (x:gpsd_adele^2^2)`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qy:A^2^2)) (y:gpsd_adele^2^2)`]
   GPS_KERNEL_ANN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Measurability on the product of two restrictions of a Haar measure of a   *)
(* jointly continuous function; bounded measurable functions on a finite     *)
(* measure space are square integrable; the fundamental domain s0.           *)
(* ------------------------------------------------------------------------- *)

let GPSD_L2_BOUNDED = prove
 (`!(m:B measure_space) (h:B->complex) b.
     measure_carrier m IN measure_finite m /\ measure_measurable m h /\
     (!x. x IN measure_carrier m ==> norm(h x) <= b)
     ==> h IN measure_lp m (&2)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MEASURE_LP_2_POW] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_BOUNDED THEN
  EXISTS_TAC `(b:real) pow 2` THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_NORM_POW_2] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NORM] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

let GPSD_SLAB_FACTS = prove
 (`!(k:A ring) alpha beta s0 nuz omega.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega
     ==> &0 < alpha /\
         s0 IN measure_sets
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                          (adele_topology k)) m) /\
         s0 IN measure_finite
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                          (adele_topology k)) m) /\
         s0 SUBSET group_carrier(general_linear_group(adele_ring k)) /\
         (!x. x IN s0
              ==> alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                  idele_norm k (ring_matrix_det (adele_ring k) x) <= beta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_measure_data] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_adele^2^2->bool`; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  REWRITE_TAC[det_norm_slab] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; gpsd_haar_tm; `alpha:real`; `beta:real`;
                 `s0:gpsd_adele^2^2->bool`]
    ADELE_GL2_HAAR_FUNDAMENTAL_DOMAIN_DET_BAND_FINITE) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring))) =
    (\(a:gpsd_adele^2^2) (g1:gpsd_adele^2^2).
        ring_matrix_mul (adele_ring k) a g1)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; GPSD_GLMUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM SET_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* On a finite measure space the integral of a bounded measurable function   *)
(* against a square integrable one is bounded by the bound, the root of the  *)
(* total measure and the L2 norm (Cauchy-Schwarz).                           *)
(* ------------------------------------------------------------------------- *)

let GPSD_PAIRING_BOUND = prove
 (`!(m:B measure_space) (g1:B->complex) (v:B->complex) b.
     measure_carrier m IN measure_finite m /\ measure_measurable m g1 /\
     &0 <= b /\ (!x. x IN measure_carrier m ==> norm(g1 x) <= b) /\
     v IN measure_lp m (&2) /\ measure_integrable m (\x. g1 x * v x)
     ==> norm(measure_integral m (\x. g1 x * v x)) <=
         (b * sqrt(measure_value m (measure_carrier m))) *
         measure_lnorm m (&2) v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g1:B->complex) IN measure_lp m (&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_L2_BOUNDED THEN EXISTS_TAC `b:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x. norm((g1:B->complex) x) pow 2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_LP_2_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `g1:B->complex`; `v:B->complex`]
    MEASURE_LP_2_NORM_MUL_CAUCHY_SCHWARZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:B measure_space`; `v:B->complex`]
    MEASURE_LNORM_2_SQRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x. (g1:B->complex) x * v x`]
    NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `i <= r ==> n <= i ==> n <= r`) THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[SQRT_POS_LE; MEASURE_VALUE_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  ASM_SIMP_TAC[SQRT_POW_2; MEASURE_VALUE_POS] THEN
  TRANS_TAC REAL_LE_TRANS
   `measure_real_integral m (\x. norm((g1:B->complex) x) pow 2) *
    measure_real_integral m (\x. norm((v:B->complex) x) pow 2)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `(b:real) pow 2`]
    MEASURE_REAL_INTEGRAL_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The constant term of the kernel is invariant under rational points in     *)
(* the second variable.                                                      *)
(* ------------------------------------------------------------------------- *)

let GPSD_KERNEL_CONST_EQUIVARIANT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex) x y
    (q:A^2^2).
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     q IN group_carrier(general_linear_group k)
     ==> cbd_kernel_const k nuz omega xc f x
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_map (adele_map k) q) y) =
         cbd_kernel_const k nuz omega xc f x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (q:A^2^2)) (y:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN
    ASM_SIMP_TAC[GPSD_GL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`] GPSD_KERNEL_CONST_AS_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOXAVG_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`;
    `\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
         else Cx(&0)`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`;
    `y:gpsd_adele^2^2`] GPS_KERNEL_EQUIVARIANT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:A^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* The kernel minus its constant term, for x in a Siegel union and y in a    *)
(* band of the determinant: bounded with any power of the height of x (the   *)
(* key estimate after moving y into a Siegel union by a rational point).     *)
(* ------------------------------------------------------------------------- *)

let GPSD_KD2_BAND_SUP = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex)
    t c u d1 d2 m a1 b1.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
                   f = (\x. vsum {j | j < m} (\j. fj j x))) /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1 /\ &0 < a1
     ==> ?bd. &0 <= bd /\
              !x y.
                x IN siegel_union k t c u d1 d2 /\
                y IN group_carrier(general_linear_group(adele_ring k)) /\
                a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                ==> norm(cbd_kernel k nuz omega xc f x y -
                         cbd_kernel_const k nuz omega xc f x y) *
                    (&1 + adelic_height k x) rpow m <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sum")
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t0:gpsd_adele^2^2->bool`
   (X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `u0:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`&1`; `&2`])))))) o
   MATCH_MP CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c0:real`; `u0:real`; `&1`; `&2`;
    `t0:gpsd_adele^2^2->bool`; `a1:real`; `b1:real`]
   CENTRE_CUT_SIEGEL_SET_SLAB_COVER) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:gpsd_adele^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cov")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `t1:gpsd_adele^2^2->bool`; `c0:real`; `u0:real`; `&1`; `&2`;
    `max m (&0)`] GPS_KERNEL_DECAY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "bd")) THEN
  EXISTS_TAC `abs bd` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                   `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPEC `y:gpsd_adele^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qy:A^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qy:A^2^2)) (y:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN
    ASM_SIMP_TAC[GPSD_GL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_kernel (k:A ring) nuz omega xc (f:gpsd_adele^2^2->complex) x
      (ring_matrix_mul (adele_ring k)
         (ring_matrix_map (adele_map k) (qy:A^2^2)) y) =
    cbd_kernel k nuz omega xc f x y /\
    cbd_kernel_const k nuz omega xc f x
      (ring_matrix_mul (adele_ring k)
         (ring_matrix_map (adele_map k) qy) y) =
    cbd_kernel_const k nuz omega xc f x y`
  (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
        `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
        `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
        `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] GPS_KERNEL_EQUIVARIANT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `qy:A^2^2` o CONJUNCT1) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      MATCH_MP_TAC GPSD_KERNEL_CONST_EQUIVARIANT THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qy:A^2^2)) (y:gpsd_adele^2^2)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[siegel_union; SIMPLE_IMAGE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < adelic_height (k:A ring) (x:gpsd_adele^2^2) /\
    &0 < adelic_height k
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_map (adele_map k) (qy:A^2^2))
             (y:gpsd_adele^2^2))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ADELIC_HEIGHT_POS]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= bd ==> a <= abs bd`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_POS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`&0`; `max m (&0)`;
      `&1 + adelic_height (k:A ring)
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_map (adele_map k) (qy:A^2^2))
                 (y:gpsd_adele^2^2))`] RPOW_MONO_LE) THEN
    REWRITE_TAC[RPOW_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For fixed x the kernel minus its constant term is continuous in y, hence  *)
(* measurable on s0.                                                         *)
(* ------------------------------------------------------------------------- *)

let GPSD_CONTINUOUS_SLICE = prove
 (`!(top:B topology) (h:B#B->complex) x.
     continuous_map (prod_topology top top,euclidean) h /\ x IN topspace top
     ==> continuous_map (top,euclidean) (\y. h(x,y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:B. (h:B#B->complex)(x,y)) = h o (\y. (x,y))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top:B topology) top` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                  CONTINUOUS_MAP_ID]);;

let GPSD_KD2_CONTINUOUS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex) x.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean)
          (\y. cbd_kernel k nuz omega xc f x y -
               cbd_kernel_const k nuz omega xc f x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
       :(gpsd_adele^2^2)topology`;
      `\p. cbd_kernel (k:A ring) nuz omega xc
             (f:gpsd_adele^2^2->complex) (FST p) (SND p)`;
      `x:gpsd_adele^2^2`] GPSD_CONTINUOUS_SLICE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC GPS_KERNEL_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\y. cbd_kernel (k:A ring) nuz omega xc
         (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
              then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
              else Cx(&0))
         (group_id(general_linear_group(adele_ring k))) y` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `y:gpsd_adele^2^2` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GPSD_KERNEL_CONST_AS_KERNEL THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`] GPSD_BOXAVG_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(gpsd_adele^2^2)topology`;
    `\p. cbd_kernel (k:A ring) nuz omega xc
           (\g1. if g1 IN group_carrier(general_linear_group(adele_ring k))
                then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
                else Cx(&0)) (FST p) (SND p)`;
    `group_id(general_linear_group(adele_ring (k:A ring))):gpsd_adele^2^2`]
   GPSD_CONTINUOUS_SLICE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GROUP_ID] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`;
    `\g1. if g1 IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then cbd_box_average k (f:gpsd_adele^2^2->complex) x g1
         else Cx(&0)`] GPS_KERNEL_CONTINUOUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let GPSD_SUP_ARITH = prove
 (`!vl n hxm bk sq l.
     &0 < vl /\ &0 < hxm /\ vl * n <= (bk / hxm * sq) * l
     ==> n * hxm <= (bk * sq) / vl * l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(bk * sq) / vl * l = (((bk / hxm * sq) * l) / vl) * hxm`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < vl` THEN UNDISCH_TAC `&0 < hxm` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH `v * n <= x ==> n * v <= x`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GPS_SUP_CUSPIDAL: on a Siegel union the convolution operator applied to   *)
(* a cuspidal function decays faster than any power of the height,           *)
(* uniformly in terms of the L2 norm on s0 (the kernel formula against the   *)
(* kernel minus its constant term, and Cauchy-Schwarz).                      *)
(* ------------------------------------------------------------------------- *)

let GPS_SUP_CUSPIDAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex)
    t c u d1 d2 m.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     &0 < (cbd_central_volume k nuz omega alpha beta) /\
     (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
                   f = (\x. vsum {j | j < m} (\j. fj j x))) /\
     FINITE t /\ t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1
     ==> ?bd. !v x.
           is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
           continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k),
             euclidean) v /\
           v IN measure_lp
                 (restrict_measure
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                             (adele_topology k)) m) s0) (&2) /\
           cuspidal_fn (general_linear_group(adele_ring k))
            (measure_scale
              (inv(measure_value
                    (@m. haar_measure (ring_additive_group(adele_ring k))
                           (adele_topology k) m)
                    (adelic_box k
                      (@w. free_basis (integer_ring,ring_of_integers k)
                             (ring_of_int k)
                             (extension_degree (subfield_generated k {},k) I)
                             w))))
              (restrict_measure
                (@m. haar_measure (ring_additive_group(adele_ring k))
                       (adele_topology k) m)
                (adelic_box k
                  (@w. free_basis (integer_ring,ring_of_integers k)
                         (ring_of_int k)
                         (extension_degree (subfield_generated k {},k) I)
                         w))))
            (\t. (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                    (ring_1(adele_ring k)))) v /\
           x IN siegel_union k t c u d1 d2
           ==> norm(conv_op k f v x) * (&1 + adelic_height k x) rpow m <=
               bd * measure_lnorm
                     (restrict_measure
                       (@m. haar_measure (general_linear_group(adele_ring k))
                              (general_linear_topology (adele_ring k)
                                 (adele_topology k)) m) s0) (&2) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sum") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`]
   GPSD_SLAB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (ASSUME_TAC o REWRITE_RULE[SUBSET]) (LABEL_TAC "s0b"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `m:real`; `alpha:real`; `beta:real`] GPSD_KD2_BAND_SUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bk:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bk"))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:gpsd_adele^2^2->bool`; `c:real`; `u:real`;
                 `d1:real`; `d2:real`] GPSD_SIEGEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "sx" o REWRITE_RULE[SUBSET] o CONJUNCT1) THEN
  SUBGOAL_THEN
   `measure_carrier
     (restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:gpsd_adele^2^2->bool)) = s0 /\
    s0 IN measure_finite
     (restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       s0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL]; ALL_TAC] THEN
  ABBREV_TAC
   `m0 = restrict_measure
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 m)
          (s0:gpsd_adele^2^2->bool)` THEN
  ABBREV_TAC `vl = cbd_central_volume (k:A ring) nuz omega alpha beta` THEN
  EXISTS_TAC
   `(bk * sqrt(measure_value (m0:(gpsd_adele^2^2)measure_space) s0)) / vl`
  THEN
  MAP_EVERY X_GEN_TAC
   [`v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
   GPS_KERNEL_CUSPIDAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "veq")) THEN
  SUBGOAL_THEN
   `&0 < (&1 + adelic_height (k:A ring) (x:gpsd_adele^2^2)) rpow m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < h ==> &0 < &1 + h`) THEN
    ASM_SIMP_TAC[ADELIC_HEIGHT_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC GPSD_SUP_ARITH THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vl * norm(conv_op (k:A ring) (f:gpsd_adele^2^2->complex) v x) =
    norm(measure_integral (m0:(gpsd_adele^2^2)measure_space)
          (\y. (cbd_kernel k nuz omega xc f x y -
                cbd_kernel_const k nuz omega xc f x y) * v y))`
  SUBST1_TAC THENL
   [USE_THEN "veq" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < vl` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m0:(gpsd_adele^2^2)measure_space`;
    `\y. cbd_kernel (k:A ring) nuz omega xc
           (f:gpsd_adele^2^2->complex) x y -
         cbd_kernel_const k nuz omega xc f x y`;
    `v:gpsd_adele^2^2->complex`;
    `bk / (&1 + adelic_height (k:A ring) (x:gpsd_adele^2^2)) rpow m`]
   GPSD_PAIRING_BOUND) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "m0" THEN MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsd_adele^2^2)topology` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure];
      MATCH_MP_TAC GPSD_KD2_CONTINUOUS THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    X_GEN_TAC `y:gpsd_adele^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    USE_THEN "bk" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_SUP_DOMAIN: on the fundamental domain s0 the convolution operator     *)
(* applied to a cuspidal function is bounded by its L2 norm on s0 (move the  *)
(* point into a Siegel union by a rational point; the operator is invariant  *)
(* by the kernel formula).                                                   *)
(* ------------------------------------------------------------------------- *)

let GPS_SUP_DOMAIN = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex).
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     &0 < (cbd_central_volume k nuz omega alpha beta) /\
     (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
                   f = (\x. vsum {j | j < m} (\j. fj j x)))
     ==> ?bd. !v x.
           is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
           continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k),
             euclidean) v /\
           v IN measure_lp
                 (restrict_measure
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                             (adele_topology k)) m) s0) (&2) /\
           cuspidal_fn (general_linear_group(adele_ring k))
            (measure_scale
              (inv(measure_value
                    (@m. haar_measure (ring_additive_group(adele_ring k))
                           (adele_topology k) m)
                    (adelic_box k
                      (@w. free_basis (integer_ring,ring_of_integers k)
                             (ring_of_int k)
                             (extension_degree (subfield_generated k {},k) I)
                             w))))
              (restrict_measure
                (@m. haar_measure (ring_additive_group(adele_ring k))
                       (adele_topology k) m)
                (adelic_box k
                  (@w. free_basis (integer_ring,ring_of_integers k)
                         (ring_of_int k)
                         (extension_degree (subfield_generated k {},k) I)
                         w))))
            (\t. (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                    (ring_1(adele_ring k)))) v /\
           x IN s0
           ==> norm(conv_op k f v x) <=
               bd * measure_lnorm
                     (restrict_measure
                       (@m. haar_measure (general_linear_group(adele_ring k))
                              (general_linear_topology (adele_ring k)
                                 (adele_topology k)) m) s0) (&2) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sum"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`]
   GPSD_SLAB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (ASSUME_TAC o REWRITE_RULE[SUBSET]) (LABEL_TAC "s0b"))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t0:gpsd_adele^2^2->bool`
   (X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `u0:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`&1`; `&2`])))))) o
   MATCH_MP CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c0:real`; `u0:real`; `&1`; `&2`;
    `t0:gpsd_adele^2^2->bool`; `alpha:real`; `beta:real`]
   CENTRE_CUT_SIEGEL_SET_SLAB_COVER) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:gpsd_adele^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cov")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `t1:gpsd_adele^2^2->bool`; `c0:real`; `u0:real`; `&1`; `&2`; `&0`]
   GPS_SUP_CUSPIDAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  MAP_EVERY X_GEN_TAC
   [`v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPEC `x:gpsd_adele^2^2`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qx:A^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qx:A^2^2)) (x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN
    ASM_SIMP_TAC[GPSD_GL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `conv_op (k:A ring) (f:gpsd_adele^2^2->complex) v x =
    conv_op k f v
     (ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map k) (qx:A^2^2)) x)`
  SUBST1_TAC THENL
   [ALL_TAC;
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[siegel_union; SIMPLE_IMAGE] THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `v:gpsd_adele^2^2->complex`; `x:gpsd_adele^2^2`]
   GPS_KERNEL_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `v:gpsd_adele^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (qx:A^2^2)) (x:gpsd_adele^2^2)`]
   GPS_KERNEL_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `measure_integral
     (restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       s0)
     (\y. cbd_kernel k nuz omega xc (f:gpsd_adele^2^2->complex)
            (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k) (qx:A^2^2)) x) y * v y) =
    measure_integral
     (restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       s0)
     (\y. cbd_kernel k nuz omega xc f x y * v y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = g1 x)
      ==> measure_integral m (f:B->real^N) = measure_integral m g1`) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    X_GEN_TAC `y:gpsd_adele^2^2` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
      `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
      `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
      `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] GPS_KERNEL_EQUIVARIANT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `qx:A^2^2` o CONJUNCT1) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Towards GPS_KERNEL_ROW. Where the kernel sum of f does not vanish, the    *)
(* idele norms of the determinants of the two points are comparable.         *)
(* ------------------------------------------------------------------------- *)

let GPSD_KF_SUPPORT = prove
 (`!(k:A ring) (f:gpsd_adele^2^2->complex).
     number_field k /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
     ==> ?al bl.
           &0 < al /\
           !x y.
             x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(adelic_kernel k f x y = Cx(&0))
             ==> al * idele_norm k (ring_matrix_det (adele_ring k) x) <=
                 idele_norm k (ring_matrix_det (adele_ring k) y) /\
                 idele_norm k (ring_matrix_det (adele_ring k) y) <=
                 bl * idele_norm k (ring_matrix_det (adele_ring k) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> ASSUME_TAC th THEN
      X_CHOOSE_THEN `cf:gpsd_adele^2^2->bool` STRIP_ASSUME_TAC th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `cf:gpsd_adele^2^2->bool`]
    GPSD_NU_COMPACT_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `al:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bl:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "band")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `x:gpsd_adele^2^2`; `y:gpsd_adele^2^2`]
    GPSD_KERNEL_VSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) ->
     ABBREV_TAC(mk_eq(`uf:(A^2^2)->bool`,
                      rand(rator(lhand(rand(lhand w))))))) THEN
  ASM_CASES_TAC `uf:(A^2^2)->bool = {}` THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]; ALL_TAC] THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:A^2^2` MP_TAC o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  EXPAND_TAC "uf" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  USE_THEN "band" (MP_TAC o SPEC
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
        (ring_matrix_map (adele_map k) (q:A^2^2))) (y:gpsd_adele^2^2)`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` GPSD_NU) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
   (LABEL_TAC "pos") (CONJUNCTS_THEN2 (LABEL_TAC "one") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (group_inv (general_linear_group(adele_ring k)) (x:gpsd_adele^2^2))
      (ring_matrix_map (adele_map k) (q:A^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring)
      (ring_matrix_det (adele_ring k)
        (ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring k))
               (x:gpsd_adele^2^2))
            (ring_matrix_map (adele_map k) (q:A^2^2)))
          (y:gpsd_adele^2^2))) =
    idele_norm k (ring_matrix_det (adele_ring k) y) /
    idele_norm k (ring_matrix_det (adele_ring k) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID] THEN
    REWRITE_TAC[real_div; REAL_MUL_AC];
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]]);;

(* For a fixed first point the kernel with central character is bounded on   *)
(* a band of the determinant of the second point.                            *)

let GPSD_KERNEL_ROW_BOUND = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsd_adele^2^2->complex) x
    a1 b1.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ &0 < a1
     ==> ?bd. &0 <= bd /\
              !y. y IN group_carrier(general_linear_group(adele_ring k)) /\
                  a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                  idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                  ==> norm(cbd_kernel k nuz omega xc f x y) <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`;
                 `{x:gpsd_adele^2^2}`] GPSD_KF_COMPACT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bf"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsd_adele^2^2->complex`]
    GPSD_KF_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:real` (X_CHOOSE_THEN `bl:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")))) THEN
  ABBREV_TAC
   `nx = idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (x:gpsd_adele^2^2))` THEN
  SUBGOAL_THEN `&0 < nx` ASSUME_TAC THENL
   [EXPAND_TAC "nx" THEN MP_TAC(SPEC `k:A ring` GPSD_NU) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `(al * nx) / (abs b1 + &1)`;
    `(bl * nx) / a1`] GPSD_OMEGA_BAND_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_LT_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `co:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "om"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`]
   GPSD_OMEGA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ou" o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `co * bf:real` THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
  X_GEN_TAC `y:gpsd_adele^2^2` THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_kernel] THEN
  USE_THEN "om" (MP_TAC o SPECL
   [`\z. adelic_kernel (k:A ring) (f:gpsd_adele^2^2->complex) x
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) (y:gpsd_adele^2^2))`;
    `bf:real`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPS_KERNEL_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:gpsd_adele` THEN DISCH_TAC THEN
    USE_THEN "bf" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:gpsd_adele^2^2`; `z:gpsd_adele`]
      GPSD_SCALED_POINT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:gpsd_adele` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:gpsd_adele^2^2`; `z:gpsd_adele`]
    GPSD_SCALED_POINT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  USE_THEN "supp" (MP_TAC o SPECL
   [`x:gpsd_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_scalar (adele_ring k) (z:gpsd_adele))
       (y:gpsd_adele^2^2)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GPSD_BAND_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`nx:real`;
    `idele_norm (k:A ring)
       (ring_matrix_det (adele_ring k) (y:gpsd_adele^2^2))`] THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_REFL]);;

let GPSD_CNJ_INV_NORM = prove
 (`!w. ~(w = Cx(&0)) ==> cnj(inv w) * Cx(norm w) * Cx(norm w) = w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CNJ_INV] THEN
  SUBGOAL_THEN `Cx(norm w) * Cx(norm(w:complex)) = w * cnj w` SUBST1_TAC
  THENL [REWRITE_TAC[GSYM COMPLEX_POW_2; COMPLEX_NORM_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(cnj w = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CNJ_EQ_0]; CONV_TAC COMPLEX_FIELD]);;

(* The row of the kernel at x, weighted by the power md of the idele norm    *)
(* of the determinant and cut off to the group, is continuous.               *)

let GPSD_ROW_CONTINUOUS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:gpsd_adele^2^2->complex) x.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean)
          (\y. if y IN group_carrier(general_linear_group(adele_ring k))
               then cnj(cbd_kernel k nuz omega xc f x y) *
                    Cx(idele_norm k (ring_matrix_det (adele_ring k) y)
                       rpow md)
               else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\y. cnj(cbd_kernel (k:A ring) nuz omega xc
              (f:gpsd_adele^2^2->complex) x y) *
        Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow md)` THEN
  CONJ_TAC THENL [SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
    MP_TAC(ISPECL
     [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
       :(gpsd_adele^2^2)topology`;
      `\p. cbd_kernel (k:A ring) nuz omega xc
             (f:gpsd_adele^2^2->complex) (FST p) (SND p)`;
      `x:gpsd_adele^2^2`] GPSD_CONTINUOUS_SLICE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC GPS_KERNEL_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_KERNEL_ROW: the conjugate row of the kernel at x, weighted by the     *)
(* power md of the idele norm of the determinant (md the modulus of the      *)
(* central character) and cut off to the group, is a continuous member:      *)
(* invariant under rational points, of central character xc, square          *)
(* integrable on s0 (bounded there), continuous.                             *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_ROW = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:gpsd_adele^2^2->complex) x.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k xc /\ has_modulus k xc md /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> (\y. if y IN group_carrier(general_linear_group(adele_ring k))
              then cnj((cbd_kernel k nuz omega xc f x y)) *
                   Cx((idele_norm k (ring_matrix_det (adele_ring k) y))
                      rpow md)
              else Cx(&0)) IN (cbd_cont_members k s0 xc)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mod")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `md:real`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`] GPSD_ROW_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cont")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`]
   GPSD_SLAB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (ASSUME_TAC o REWRITE_RULE[SUBSET]) (LABEL_TAC "s0b"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`; `alpha:real`; `beta:real`]
   GPSD_KERNEL_ROW_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rb"))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_CHOICES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPEC `k:A ring` GPSD_NU) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "one") (K ALL_TAC)))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "img" o CONJUNCT1) THEN
  REWRITE_TAC[cbd_cont_members; cont_member_submodule; member_submodule;
              automorphic_function; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g0:gpsd_adele^2^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) c)
      (g0:gpsd_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_CLOSED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`; `g0:gpsd_adele^2^2`] GPS_KERNEL_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A^2^2` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[REAL_MUL_LID];
    MAP_EVERY X_GEN_TAC [`a0:gpsd_adele`; `g0:gpsd_adele^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g0:gpsd_adele^2^2`; `a0:gpsd_adele`]
    GPSD_SCALED_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_adele^2^2->bool`;
    `nuz:(gpsd_adele)measure_space`; `omega:gpsd_adele->bool`;
    `xc:gpsd_adele->complex`; `f:gpsd_adele^2^2->complex`;
    `x:gpsd_adele^2^2`; `g0:gpsd_adele^2^2`] GPS_KERNEL_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a0:gpsd_adele` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[CNJ_MUL; REAL_POW_2; RPOW_MUL; CX_MUL] THEN
  USE_THEN "mod" (MP_TAC o SPEC `a0:gpsd_adele` o
    REWRITE_RULE[has_modulus]) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPEC `(xc:gpsd_adele->complex) a0` GPSD_CNJ_INV_NORM) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `xc:gpsd_adele->complex`]
      HECKE_CHARACTER) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `a0:gpsd_adele` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING];
    MATCH_MP_TAC GPSD_L2_BOUNDED THEN
  EXISTS_TAC `bd * (alpha rpow md + beta rpow md)` THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsd_adele^2^2)topology` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure]; USE_THEN "cont" ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `y:gpsd_adele^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
  MP_TAC(ISPECL
   [`alpha:real`; `beta:real`;
    `idele_norm (k:A ring)
       (ring_matrix_det (adele_ring k) (y:gpsd_adele^2^2))`;
    `md:real`] RPOW_SLAB_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
  CONJ_TAC THENL
   [USE_THEN "rb" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The end: the interface, the flag and the type abbreviation as they were.  *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_gps_decay_saved_interface;;
type_invention_error := cbd_gps_decay_saved_tie;;
remove_type_abbrev "gpsd_adele";;
