(* ========================================================================= *)
(* Change of variables for additive Haar measures on the adeles:             *)
(* - HAAR_MEASURE_INTEGRAL_AUTOMORPHISM: for a Haar measure m of G and       *)
(*   mutually inverse group automorphisms f, g that are homeomorphisms,      *)
(*   h o f is integrable iff h is, and the integral of h o f is the Haar     *)
(*   modulus of g times the integral of h;                                   *)
(* - HAAR_MEASURE_INTEGRAL_RING_AFFINE: the same for x |-> a x + b on a      *)
(*   second countable topological ring (a a unit, b in the carrier);         *)
(* - MEASURE_INTEGRAL_ADELE_HAAR_AFFINE: on the adeles of a number field k,  *)
(*   for EVERY Haar measure m of the additive group, the integral of         *)
(*   x |-> f(a x + b) is inv(idele_norm k a) times the integral of f.        *)
(* ========================================================================= *)

needs "FLT/adelichaar.ml";;

(* ------------------------------------------------------------------------- *)
(* Haar integrals under a group automorphism that is a homeomorphism.        *)
(* (The local lets are a copy of those of                                    *)
(* ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT in FLT/adelichaar.ml.)              *)
(* ------------------------------------------------------------------------- *)
let HAAR_MEASURE_INTEGRAL_AUTOMORPHISM =
  let HIA_SET_TRANSPORT = prove
   (`!(c:A->bool) (f:A->A) g (P:A->bool).
       (!x. x IN c ==> f x IN c /\ g(f x) = x) /\
       (!y. y IN c ==> g y IN c /\ f(g y) = y)
       ==> {x | x IN c /\ P(f x)} = IMAGE g {y | y IN c /\ P y}`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[]) in

  let HIA_HAAR_SETS_TRANSPORT = prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !P. ({x | x IN measure_carrier m /\ P(f x)} IN measure_sets m <=>
                {y | y IN measure_carrier m /\ P y} IN measure_sets m) /\
               ({x | x IN measure_carrier m /\ P(f x)} IN measure_finite m <=>
                {y | y IN measure_carrier m /\ P y} IN measure_finite m) /\
               ({y | y IN measure_carrier m /\ P y} IN measure_sets m
                ==> measure_value m {x | x IN measure_carrier m /\ P(f x)} =
                    haar_modulus G top g *
                    measure_value m {y | y IN measure_carrier m /\ P y})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`group_carrier G:A->bool`; `f:A->A`; `g:A->A`; `P:A->bool`]
      HIA_SET_TRANSPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC `s = {y | y IN group_carrier G /\ (P:A->bool) y}` THEN
    SUBGOAL_THEN `IMAGE (f:A->A) (IMAGE g s) = s` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `g:A->A`]
      HAAR_MODULUS) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `f:A->A`]
      HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (g:A->A) s` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->bool` o CONJUNCT2) THEN
    ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]) in

  let HIA_RIC = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
        MATCH_MP REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in

  let HIA_HAAR_REAL_INTEGRABLE_TRANSPORT = prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !h:A->real.
             (measure_measurable m (lift o (h o f)) <=>
              measure_measurable m (lift o h)) /\
             (measure_real_integrable m (h o f) <=>
              measure_real_integrable m h)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HIA_HAAR_SETS_TRANSPORT) THEN
    SUBGOAL_THEN `&0 < haar_modulus G top (g:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[HAAR_MODULUS]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(GEN `t:real` (BETA_RULE(SPEC `\y:A. t < (h:A->real) y` th))) THEN
      MP_TAC(GEN `t:real` (BETA_RULE(SPEC `\y:A. t < abs((h:A->real) y)` th))))
    THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(a <=> b) /\ (b ==> (c <=> d)) /\ (~b ==> ~c /\ ~d)
                       ==> (a <=> b) /\ (c <=> d)`) THEN
    REWRITE_TAC[measure_real_integrable] THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL; o_THM] THEN
    CONJ_TAC THENL [ALL_TAC; SMT_TAC[]] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!t. {x | x IN measure_carrier m /\ t < abs((h:A->real) x)} IN
          measure_sets m`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`]
        MEASURE_MEASURABLE_REAL_ABS) THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL; ETA_AX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC(TAUT `(b <=> c) ==> (a /\ b <=> a /\ c)`) THEN
    MATCH_MP_TAC HIA_RIC THEN ASM_REAL_ARITH_TAC) in

  let HIA_HAAR_REAL_INTEGRAL_TRANSPORT = prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !h:A->real. measure_real_integral m (h o f) =
                       haar_modulus G top g * measure_real_integral m h`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HIA_HAAR_REAL_INTEGRABLE_TRANSPORT) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HIA_HAAR_SETS_TRANSPORT) THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < haar_modulus G top (g:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[HAAR_MODULUS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:A->real. (!x. x IN measure_carrier m ==> &0 <= h x) /\
                  measure_real_integrable m h
                  ==> measure_real_integral m (h o (f:A->A)) =
                      haar_modulus G top (g:A->A) * measure_real_integral m h`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:A->real` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(!x. x IN measure_carrier m ==> &0 <= ((h:A->real) o (f:A->A)) x) /\
        measure_real_integrable m (h o f)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!t. {x | x IN measure_carrier m /\ t < (h:A->real) x} IN measure_sets m`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[measure_real_integrable; MEASURE_MEASURABLE_REAL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term ((=) `P:A->bool`)) (concl th)
        then MP_TAC(GEN `t:real`
               (BETA_RULE(SPEC `\y:A. t < (h:A->real) y` th)))
        else failwith "") THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
      MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`]
        MEASURE_REAL_INTEGRABLE_POS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `h:A->real` THEN
    ASM_CASES_TAC `measure_real_integrable m (h:A->real)` THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[measure_real_integral] THEN REAL_ARITH_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(h:A->real) o (f:A->A)`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[o_THM; REAL_SUB_LDISTRIB] THEN
    BINOP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. max ((h:A->real) x) (&0)`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. max (--(h:A->real) x) (&0)`)] THEN
    ASM_REWRITE_TAC[o_DEF; REAL_LE_MAX; REAL_LE_REFL]) in

  prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !h:A->real^N.
             (measure_integrable m (h o f) <=> measure_integrable m h) /\
             measure_integral m (h o f) =
             haar_modulus G top g % measure_integral m h`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HIA_HAAR_REAL_INTEGRABLE_TRANSPORT) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HIA_HAAR_REAL_INTEGRAL_TRANSPORT) THEN
    SUBGOAL_THEN
     `!i. (\x. ((h:A->real^N) o (f:A->A)) x$i) = (\x. h x$i) o f`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(a <=> b) /\ ((a <=> b) ==> c) ==> (a <=> b) /\ c`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[measure_integrable]; DISCH_TAC] THEN
    REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The affine change of variables x |-> a x + b for a Haar measure of the    *)
(* additive group of a second countable topological ring.                    *)
(* ------------------------------------------------------------------------- *)
let HAAR_MEASURE_INTEGRAL_RING_AFFINE =
  let HRA_RMUL_AUT = prove
     (`!r:A ring a. ring_unit r a
         ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
      (* Library/ring_groups.ml *)
      ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in

  let HRA_TOPRING_MUL_HOMEO = prove
     (`!(r:A ring) top a.
            topological_ring r top /\ ring_unit r a
            ==> homeomorphic_map (top,top) (ring_mul r a)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
      ASSUME_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
            THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ALL_TAC] THEN
      REWRITE_TAC[homeomorphic_maps] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID]) in

  let HRA_TRANSLATE = prove
   (`!(r:B ring) (m:B measure_space) c (h:B->real^N).
       left_invariant_measure (ring_additive_group r) m /\ c IN ring_carrier r
       ==> (measure_integrable m (\x. h(ring_add r c x)) <=>
            measure_integrable m h) /\
           measure_integral m (\x. h(ring_add r c x)) = measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (h:B->real^N)(ring_add r c x)$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral m (\x. h(ring_add r c x)$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`ring_additive_group(r:B ring)`; `m:B measure_space`;
                     `c:B`; `\x. (h:B->real^N) x$i`]
        LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integrable; measure_integral]) in

  prove
   (`!(r:B ring) top m a b (f:B->real^N).
       haar_measure (ring_additive_group r) top m /\
       topological_ring r top /\ second_countable top /\
       ring_unit r a /\ b IN ring_carrier r
       ==> (measure_integrable m (\x. f(ring_add r (ring_mul r a x) b)) <=>
            measure_integrable m f) /\
           measure_integral m (\x. f(ring_add r (ring_mul r a x) b)) =
           haar_modulus (ring_additive_group r) top
             (ring_mul r (ring_inv r a)) % measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier r /\ ring_unit r (ring_inv r a)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_INV] THEN ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:B ring`; `m:B measure_space`; `b:B`; `f:B->real^N`]
      HRA_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_additive_group (r:B ring)`; `top:B topology`; `m:B measure_space`;
      `ring_mul (r:B ring) a`; `ring_mul (r:B ring) (ring_inv r a)`]
     HAAR_MEASURE_INTEGRAL_AUTOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HRA_RMUL_AUT; HRA_TOPRING_MUL_HOMEO;
                   RING_ADDITIVE_GROUP; RING_MUL; RING_INV; RING_MUL_ASSOC;
                   RING_MUL_LINV; RING_MUL_RINV; RING_MUL_LID];
      DISCH_THEN(MP_TAC o SPEC `\y. (f:B->real^N)(ring_add r b y)`)] THEN
    MP_TAC(ISPECL
     [`m:B measure_space`;
      `\x. (f:B->real^N)(ring_add r (ring_mul r a x) b)`;
      `(\y. (f:B->real^N)(ring_add r b y)) o ring_mul r a`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN
      ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The affine change of variables on the adeles: the Haar modulus of         *)
(* x |-> a x is the idele norm (HAAR_MODULUS_ADELE_MUL).                     *)
(* ------------------------------------------------------------------------- *)
let MEASURE_INTEGRAL_ADELE_HAAR_AFFINE =
  let AHA_IDELE_NORM_1 = prove
   (`!k:A ring. number_field k ==> idele_norm k (ring_1 (adele_ring k)) = &1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (ring_1 (adele_ring k))`
    ASSUME_TAC THENL [REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`;
                   `ring_1 (adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`]
      IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`idele_norm k (ring_1 (adele_ring (k:A ring)))`,`n:real`) THEN
    CONV_TAC REAL_FIELD) in

  let AHA_IDELE_NORM_INV = prove
   (`!(k:A ring) x.
       number_field k /\ ring_unit (adele_ring k) x
       ==> idele_norm k (ring_inv (adele_ring k) x) = inv(idele_norm k x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `idele_norm (k:A ring)
        (ring_mul (adele_ring k) x (ring_inv (adele_ring k) x)) =
      idele_norm k x * idele_norm k (ring_inv (adele_ring k) x)`
    MP_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_MUL THEN ASM_SIMP_TAC[RING_UNIT_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RINV; AHA_IDELE_NORM_1] THEN
    SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` MP_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD) in

  prove
   (`!(k:A ring) m a b f.
       number_field k /\
       haar_measure (ring_additive_group (adele_ring k)) (adele_topology k) m /\
       ring_unit (adele_ring k) a /\ b IN ring_carrier (adele_ring k)
       ==> (measure_integrable m
            (\x. f(ring_add (adele_ring k) (ring_mul (adele_ring k) a x) b)) <=>
            measure_integrable m f) /\
           measure_integral m
             (\x. f(ring_add (adele_ring k) (ring_mul (adele_ring k) a x) b)) =
           Cx(inv(idele_norm k a)) * measure_integral m f`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      (INST_TYPE [`:2`,`:N`] HAAR_MEASURE_INTEGRAL_RING_AFFINE))) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING;
                 SECOND_COUNTABLE_ADELE_TOPOLOGY] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[HAAR_MODULUS_ADELE_MUL; RING_UNIT_INV; AHA_IDELE_NORM_INV;
                 COMPLEX_CMUL]);;
