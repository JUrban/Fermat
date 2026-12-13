(* ========================================================================= *)
(* Fundamental domains of the principal ideles and integration against the   *)
(* idele norm: a fundamental domain d of the principal ideles in the         *)
(* ideles of a number field k, finiteness and positivity of the Haar         *)
(* measure of norm bands in d, and the formula integral over d of f(N x) =   *)
(* V * integral over (0,inf) of f(y) / y.                                    *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/fundomain.ml";;
needs "FLT/ideles.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/ideleclass_haar.ml";;
needs "FLT/exactfundomain.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/idelenormone.ml";;

(* ------------------------------------------------------------------------- *)
(* A real function continuous on the positive reals composed with the        *)
(* idele norm is continuous on the ideles. The local lemma is a copy of      *)
(* REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP of the library file                  *)
(* Autoformalization/sarkovskii.ml (not loaded here).                        *)
(* ------------------------------------------------------------------------- *)
let CONTINUOUS_MAP_IDELE_NORM_COMPOSE = prove
 (`!(k:A ring) g.
        number_field k /\ g real_continuous_on {s | &0 < s}
        ==> continuous_map (idele_topology k,euclideanreal) (g o idele_norm k)`,
  let lemma = prove
   (`!f s.
          f real_continuous_on s <=>
          continuous_map
           (subtopology euclideanreal s,euclideanreal) f`,
    (* Multivariate/realanalysis.ml *)
    ACCEPT_TAC REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP) in
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology euclideanreal {s:real | &0 < s}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; SUBSET; FORALL_IN_IMAGE;
                 TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM; IDELE_NORM_POS];
    ASM_REWRITE_TAC[GSYM lemma]]);;

(* ------------------------------------------------------------------------- *)
(* A fundamental domain d of the principal ideles meets each norm band       *)
(* a <= N x <= b with 0 < a in a set of finite Haar measure (the class       *)
(* images of the band lie in a compact set of the idele class group).        *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE =
  let RING_UNIT_REARRANGE_LEMMA = prove
   (`!r u v x:B.
          ring_unit r u /\ ring_unit r v /\ x IN ring_carrier r
          ==> ring_mul r (ring_mul r (ring_inv r v) x) v = x /\
              ring_mul r (ring_inv r u)
                (ring_mul r v (ring_mul r u (ring_mul r (ring_inv r v) x))) =
              x`,
    let th1 = RING_RULE
     `!r a b x:B. a IN ring_carrier r /\ b IN ring_carrier r /\
                  x IN ring_carrier r
                  ==> ring_mul r (ring_mul r a x) b = ring_mul r (ring_mul r a
                      b) x`
    and th2 = RING_RULE
     `!r a b c d x:B.
          a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
          d IN ring_carrier r /\ x IN ring_carrier r
          ==> ring_mul r a (ring_mul r b (ring_mul r c (ring_mul r d x))) =
              ring_mul r (ring_mul r a c) (ring_mul r (ring_mul r d b) x)` in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier r /\ v IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul r (ring_mul r (ring_inv r v) v) x:B` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC th1 THEN ASM_SIMP_TAC[RING_INV];
        ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_LID]];
      TRANS_TAC EQ_TRANS
       `ring_mul r (ring_mul r (ring_inv r u) u)
                   (ring_mul r (ring_mul r (ring_inv r v) v) x):B` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC th2 THEN ASM_SIMP_TAC[RING_INV];
        ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_LID]]]) in
  let IDELE_NORM_BAND_CLASS_COMPACT = prove
   (`!(k:A ring) a b.
          number_field k /\ &0 < a
          ==> ?c. compact_in (idele_class_topology k) c /\
                  !x. ring_unit (adele_ring k) x /\
                      a <= idele_norm k x /\ idele_norm k x <= b
                      ==> right_coset (unit_group(adele_ring k))
                                      (principal_ideles k) x IN c`,
    let coset_lemma = prove
     (`!G h p z:B. h subgroup_of G /\ p IN h /\ z IN group_carrier G
                   ==> right_coset G h (group_mul G p z) = right_coset G h z`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(p:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; GSYM GROUP_MUL_ASSOC;
                   GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID]) in
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN
        `w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool` STRIP_ASSUME_TAC o
      MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
    FIRST_ASSUM(X_CHOOSE_THEN
        `s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` STRIP_ASSUME_TAC o
      MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
    SUBGOAL_THEN `!r. &0 < r ==> ring_unit (adele_ring k)
        ((s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) r)`
    ASSUME_TAC THENL
     [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
          THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING;
                   REAL_RING_CLAUSES; IN_UNIV; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    EXISTS_TAC
     `IMAGE (right_coset (unit_group(adele_ring k)) (principal_ideles k))
            (group_setmul (unit_group(adele_ring k))
                          (IMAGE
                              (s:real->((A->real^2)->real^2)#
                                  ((A->bool)->(num->A->bool)#
                                      (num->A->bool)->bool))
                                          (real_interval[a,b])) w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `idele_topology(k:A ring)` THEN
      ASM_SIMP_TAC[IDELE_CLASS_TOPOLOGY_BASIC] THEN
      MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `subtopology euclideanreal {x:real | &0 < x}` THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEANREAL_INTERVAL]
          THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
          ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC
        `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN STRIP_TAC THEN
    ABBREV_TAC `t = idele_norm k
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` THEN
    SUBGOAL_THEN `&0 < (t:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
        THEN
    ABBREV_TAC
     `y = ring_mul (adele_ring k) (ring_inv (adele_ring k)
         ((s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)) t)) x` THEN
    SUBGOAL_THEN
        `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) IN ring_carrier(adele_ring k)` ASSUME_TAC
                THENL
     [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring k)
        (y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) /\ idele_norm k y = &1`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_unit (adele_ring k)
         (y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))` ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
        ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN `ring_mul (adele_ring k) y
          ((s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)) t) = x`
      ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN
        MP_TAC(ISPECL [`adele_ring(k:A ring)`;
            `(s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)) t`;
                       `(s:real->((A->real^2)->real^2)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t`;
                               `x:((A->real^2)->real^2)#
                                   ((A->bool)->(num->A->bool)#
                                       (num->A->bool)->bool)`]
                                           RING_UNIT_REARRANGE_LEMMA) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
          `y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)`;
                  `(s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)) t`] IDELE_NORM_MUL) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `&0 < (t:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
        `y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `adele_map k (q:A) IN principal_ideles k` ASSUME_TAC THENL
     [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (q:A))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mul (adele_ring k)
        ((s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) t)
                  (ring_mul (adele_ring k) (adele_map k (q:A)) y)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (adele_ring k) (ring_inv (adele_ring k) (adele_map k (q:A)))
          (ring_mul (adele_ring k)
              ((s:real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)) t)
             (ring_mul (adele_ring k) (adele_map k q) y)) = x`
      (SUBST1_TAC o SYM) THENL
       [EXPAND_TAC "y" THEN
        MP_TAC(ISPECL [`adele_ring(k:A ring)`; `adele_map k (q:A)`;
                       `(s:real->((A->real^2)->real^2)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t`;
                               `x:((A->real^2)->real^2)#
                                   ((A->bool)->(num->A->bool)#
                                       (num->A->bool)->bool)`]
                                           RING_UNIT_REARRANGE_LEMMA) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A
          ring)`;
                     `ring_inv (adele_ring k) (adele_map k (q:A))`;
                     `ring_mul (adele_ring k)
                         ((s:real->((A->real^2)->real^2)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                                 t)
                        (ring_mul (adele_ring k) (adele_map k (q:A)) y)`]
         coset_lemma) THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[UNIT_GROUP] THEN ASM_SMT_TAC[];
      REWRITE_TAC[group_setmul; UNIT_GROUP; IN_ELIM_THM; IN_IMAGE;
                  IN_REAL_INTERVAL] THEN
      ASM_SMT_TAC[]]) in
  prove
 (`!(k:A ring) m d a b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
        &0 < a
        ==> d INTER {x | ring_unit (adele_ring k) x /\
                         a <= idele_norm k x /\ idele_norm k x <= b}
            IN measure_finite m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:real`; `b:real`]
    IDELE_NORM_BAND_CLASS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `c:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`;
              `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool`]
    IDELE_CLASS_PUSHFORWARD_MEASURE_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[UNIT_GROUP] THEN
  DISCH_THEN(MP_TAC o SPEC
      `c:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
      `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  MP_TAC(ISPECL
   [`right_coset (unit_group(adele_ring k)) (principal_ideles(k:A ring))`;
    `group_carrier(idele_class_group(k:A ring))`;
    `restrict_measure m
        (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool)`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN REWRITE_TAC[idele_class_group] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
                 ABELIAN_UNIT_GROUP; PRINCIPAL_IDELES_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC
        `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN DISCH_TAC THEN
    EXISTS_TAC
        `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET;
                  TOPSPACE_IDELE_TOPOLOGY; UNIT_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC
      `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          | x IN d /\
                       right_coset (unit_group(adele_ring k))
                                   (principal_ideles k) x IN c}` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MP_TAC(ISPECL [`idele_norm(k:A ring)`; `idele_topology(k:A ring)`;
                   `euclideanreal`; `real_interval[a,b]`]
      CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; TOPSPACE_IDELE_TOPOLOGY] THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL; CONJ_ASSOC];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling a norm band by c > 0 does not change its measure in d.            *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_SCALE = prove
 (`!(k:A ring) m d a b c.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
        &0 < c
        ==> measure_value m
             (d INTER {x | ring_unit (adele_ring k) x /\
                           c * a <= idele_norm k x /\ idele_norm k x <= c * b})
                               =
            measure_value m
             (d INTER {x | ring_unit (adele_ring k) x /\
                           a <= idele_norm k x /\ idele_norm k x <= b})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`] EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
      `u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
          STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `measure_carrier m =
      {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          | ring_unit (adele_ring k) x}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `left_invariant_measure (unit_group(adele_ring(k:A ring))) m`
       THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[left_invariant_measure]) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
      `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k) x}`
  ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `principal_ideles k subgroup_of unit_group(adele_ring(k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       z IN principal_ideles k /\ ring_unit (adele_ring k) x
              ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) z x) /\
                  idele_norm k (ring_mul (adele_ring k) z x) = idele_norm k x`
  ASSUME_TAC THENL
   [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit (adele_ring k)
        (z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM; principal_ideles;
                  IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_RING `a = &1 ==> a * b = b:real`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit k (q:A)` THEN SIMP_TAC[ring_unit];
      DISCH_THEN SUBST_ALL_TAC] THEN
    UNDISCH_TAC `ring_unit k (ring_0 k:A)` THEN REWRITE_TAC[RING_UNIT_0] THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN
    MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b.
       {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           | ring_unit (adele_ring k) x /\
                   a <= idele_norm k x /\ idele_norm k x <= b} IN measure_sets
                       m`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MP_TAC(ISPECL [`idele_norm(k:A ring)`; `idele_topology(k:A ring)`;
                   `euclideanreal`; `real_interval[a,b]`]
      CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; TOPSPACE_IDELE_TOPOLOGY] THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL; CONJ_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A
      ring)`;
                 `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))measure_space`;
                         `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)->bool`;
                                 `u:((A->real^2)->real^2)#
                                     ((A->bool)->(num->A->bool)#
                                         (num->A->bool)->bool)`]
    FUNDAMENTAL_DOMAIN_LEFT_COSET) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[UNIT_GROUP];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A
      ring)`;
                 `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))measure_space`;
                         `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)->bool`;
                 `left_coset (unit_group(adele_ring(k:A ring))) u
                     (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)->bool)`;
                 `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool) | ring_unit (adele_ring k) x /\
                           c * a <= idele_norm k x /\ idele_norm k x <= c * b}`]
    FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ) THEN
  REWRITE_TAC[UNIT_GROUP] THEN
  ASM_SIMP_TAC[COUNTABLE_PRINCIPAL_IDELES] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `left_coset (unit_group(adele_ring k)) u d INTER
    {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool) |
        ring_unit (adele_ring k) x /\
             c * a <= idele_norm k x /\ idele_norm k x <= c * b} =
    left_coset (unit_group(adele_ring k)) u
     (d INTER {x | ring_unit (adele_ring k) x /\
                   a <= idele_norm k x /\ idele_norm k x <= b})`
  SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; UNIT_GROUP] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:B. x IN d ==> (P((f:B->C) x) <=> Q x))
      ==> IMAGE f d INTER {y:C | P y} = IMAGE f (d INTER {x | Q x})`) THEN
    X_GEN_TAC
        `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring k)
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` ASSUME_TAC THENL
     [UNDISCH_TAC
         `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k)
                 x}` THEN
      UNDISCH_TAC
          `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)) IN d` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
      `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`;
                 `u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)`;
                 `d INTER
                     {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool) | ring_unit (adele_ring k) x /\
                                  a <= idele_norm k x /\ idele_norm k x <= b}`]
    LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k)
                x}` THEN
    SET_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* There is a fundamental domain of the principal ideles on which the        *)
(* powers of min (N x) (inv(N x)) times powers of the norm are integrable    *)
(* (band measures grow at most linearly; layer-cake integral).               *)
(* ------------------------------------------------------------------------- *)
let EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE =
  let EXACT_IMP_FUNDAMENTAL_DOMAIN = prove
   (`!(G:A group) h (m:A measure_space) d.
          h subgroup_of G /\ measure_carrier m = group_carrier G /\
          d IN measure_sets m /\
          (!x. x IN group_carrier G ==> ?!z. z IN h /\ group_mul G z x IN d)
          ==> fundamental_domain h (group_mul G) m d`,
    REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[fundamental_domain] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SMT_TAC[EXISTS_UNIQUE_THM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_NULL_EMPTY]
     `s = {} ==> measure_null (m:A measure_space) s`) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:A` THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ w IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_mul G (group_inv G w) z) a:A = b`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
      SUBGOAL_THEN `group_mul G z a:A = group_mul G w b` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_id G:A`; `group_mul G (group_inv G w) z:A`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV; GROUP_MUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM `group_mul G (w:A)`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID;
                 GROUP_MUL_RID] THEN
    ASM_MESON_TAC[]) in
  let IDELE_EXACT_FUNDAMENTAL_DOMAIN = prove
   (`!(k:A ring) m.
          number_field k /\
          haar_measure (unit_group(adele_ring k)) (idele_topology k) m
          ==> ?d. fundamental_domain (principal_ideles k) (ring_mul (adele_ring
              k))
                                     m d /\
                  (!x. ring_unit (adele_ring k) x
                       ==> ?!z. z IN principal_ideles k /\
                                ring_mul (adele_ring k) z x IN d)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN
     `measure_carrier m = group_carrier(unit_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `idele_topology(k:A
        ring)`;
                   `principal_ideles(k:A ring)`]
      EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; SECOND_COUNTABLE_IDELE_TOPOLOGY;
                 PRINCIPAL_IDELES_SUBGROUP] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[UNIT_GROUP] THEN
         ASM_SIMP_TAC[PRINCIPAL_IDELES_OPEN_INTER_SING];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
        `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN
         `u:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)->bool` (X_CHOOSE_THEN
                 `v:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (ASSUME_TAC o SYM))))) ASSUME_TAC) THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
     [UNDISCH_TAC
       `!s:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->bool. borel_in (idele_topology(k:A ring)) s
               ==> s IN measure_sets m` THEN
      DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "d" THEN
      MATCH_MP_TAC BOREL_IN_UNIONS THEN
      REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV] THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN GEN_TAC THEN
      MATCH_MP_TAC BOREL_IN_DIFF THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A
        ring)`;
                   `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))measure_space`;
                           `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                               (num->A->bool)->bool)->bool`]
      EXACT_IMP_FUNDAMENTAL_DOMAIN) THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY]) in
  let REAL_INTEGRABLE_INV_SQRT_CUTOFF = prove
   (`!K. (\t. if t <= &1 then K * inv(sqrt t) else &0) real_integrable_on
         {t | &0 < t}`,
    GEN_TAC THEN
    SUBGOAL_THEN `(\t. inv(sqrt t)) real_integrable_on real_interval[&0,&1]`
    ASSUME_TAC THENL
     [REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `(\t. &2 * sqrt t) (&1) - (\t. &2 * sqrt t) (&0)` THEN
      MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR THEN
      REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
        REWRITE_TAC[ETA_AX; REAL_CONTINUOUS_ON_SQRT];
        X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC
            THEN
        MP_TAC(ISPEC `t:real` HAS_REAL_DERIVATIVE_SQRT) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `&2:real` o MATCH_MP
            HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        SUBGOAL_THEN `&0 < sqrt t` MP_TAC THENL
         [ASM_SIMP_TAC[SQRT_POS_LT]; CONV_TAC REAL_FIELD]];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    FIRST_ASSUM(MP_TAC o SPEC `K:real` o MATCH_MP REAL_INTEGRABLE_LMUL) THEN
    ONCE_REWRITE_TAC[GSYM REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; IN_REAL_INTERVAL; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `t:real` THEN
    ASM_CASES_TAC `(t:real) = &0` THEN
    ASM_REWRITE_TAC[SQRT_0; REAL_INV_0; REAL_MUL_RZERO; REAL_LT_REFL] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC) in
  let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_LINEAR = prove
   (`!(k:A ring) m d.
          number_field k /\
          haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
          fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
          ==> ?K. &0 <= K /\
                  !x. &1 <= x
                      ==> measure_value m
                           (d INTER {y | ring_unit (adele_ring k) y /\
                                         inv x <= idele_norm k y /\
                                         idele_norm k y <= x})
                          <= K * x`,
    
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `B = \a b. d INTER
        {y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | ring_unit (adele_ring k) y /\
                                           a <= idele_norm k y /\
                                           idele_norm k y <= b}` THEN
    SUBGOAL_THEN `!a b. &0 < a ==>
        (B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) a b IN measure_finite m`
    ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `C = measure_value m
        ((B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) (&1) (&2))` THEN
    ABBREV_TAC `C0 = measure_value m
        ((B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) (inv(&2)) (&2))` THEN
    SUBGOAL_THEN
     `!y z. &0 < y /\ z = y * &2
            ==> measure_value m
                ((B:real->real->((A->real^2)->real^2)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) y z)
                        = C`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["C"; "B"] THEN
      MP_TAC(ISPECL [`k:A ring`;
          `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))measure_space`;
                  `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->bool`;
                     `&1:real`; `&2:real`; `y:real`]
        IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_SCALE) THEN
      ASM_REWRITE_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (C:real) /\ &0 <= (C0:real)` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["C"; "C0"] THEN REWRITE_TAC[MEASURE_VALUE_POS];
      ALL_TAC] THEN
    EXISTS_TAC `&2 * (C:real) + C0` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!x. &1 <= x /\ x <= &2
                      ==> measure_value m
                          ((B:real->real->((A->real^2)->real^2)#
                              ((A->bool)->(num->A->bool)#
                                  (num->A->bool)->bool)->bool) (inv x) x)
                          <= (&2 * C + C0) * x`
    (LABEL_TAC "small") THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `C0:real` THEN CONJ_TAC
         THENL
       [EXPAND_TAC "C0" THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
        ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_ARITH `&1 <= (x:real) ==> &0 < x`;
                     REWRITE_RULE[SUBSET] MEASURE_FINITE_SUBSET_SETS;
                     REAL_ARITH `&0 < inv(&2)`] THEN
        EXPAND_TAC "B" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        SUBGOAL_THEN `inv(&2) <= inv x` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
          ASM_SMT_TAC[REAL_LE_TRANS]];
        MATCH_MP_TAC(REAL_ARITH `&0 <= (C:real) /\ C0 * &1 <= C0 * x /\ &0 <= C
            * (x - &1)
                                 ==> C0 <= (&2 * C + C0) * x`) THEN
        ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_SUB_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. &1 <= x /\ x <= &2 pow n
            ==> measure_value m
                ((B:real->real->((A->real^2)->real^2)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) (inv
                        x) x)
                <= (&2 * C + C0) * x`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow] THEN REPEAT STRIP_TAC THEN
      USE_THEN "small" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN REWRITE_TAC[real_pow] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(x:real) <= &2` THENL
     [USE_THEN "small" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `inv(x / &2) = &2 * inv x /\ &2 * inv x <= x / &2 /\
                  &0 < inv x`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REAL_INV_DIV] THEN REWRITE_TAC[real_div];
        MP_TAC(SPECL [`&2:real`; `x:real`] REAL_LE_INV2) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
      SUBGOAL_THEN
     `(B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)->bool) (inv x) x IN measure_finite m /\
      B (inv x) (&2 * inv x) IN measure_finite m /\
      B (inv(x / &2)) (x / &2) IN measure_finite m /\
      B (x / &2) x IN measure_finite m`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
     `measure_value m
         ((B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)->bool) (inv x) (&2 * inv x)) +
      (measure_value m (B (inv(x / &2)) (x / &2)) +
       measure_value m (B (x / &2) x))` THEN
    CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS
     `measure_value m
         ((B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)->bool) (inv x) (&2 * inv x) UNION
                       (B (inv(x / &2)) (x / &2) UNION B (x / &2) x))` THEN
    CONJ_TAC THENL
         [MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] MEASURE_FINITE_SUBSET_SETS) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT(MATCH_MP_TAC MEASURE_FINITE_UNION THEN CONJ_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "B" THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
          TRANS_TAC REAL_LE_TRANS
     `measure_value m
         ((B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)->bool) (inv x) (&2 * inv x)) +
      measure_value m (B (inv(x / &2)) (x / &2) UNION B (x / &2) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_SUBADDITIVE;
      MATCH_MP_TAC(REAL_ARITH `(u:real) <= v ==> a + u <= a + v`) THEN
      MATCH_MP_TAC MEASURE_VALUE_SUBADDITIVE] THEN
    REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC MEASURE_FINITE_UNION THEN CONJ_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
     `measure_value m
         ((B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)->bool) (inv x) (&2 * inv x)) = C /\
      measure_value m
          ((B:real->real->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)->bool) (x / &2) x) = C`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `x / &2` o
      check (fun th -> free_in `n:num` (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
     `K <= K * (x / &2) /\ &2 * C <= K
      ==> b <= K * (x / &2) ==> C + b + C <= K * x`) THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `x:real` REAL_ARCH_POW2) THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real`]) THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC) in
  let REAL_MIN_INV_POW_RPOW_BOUND = prove
   (`!n r s. abs r + &2 <= &n /\ &0 < s
             ==> &0 < min s (inv s) pow n * s rpow r /\
                 min s (inv s) pow n * s rpow r <= min s (inv s) pow 2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; RPOW_POS_LT; REAL_POW_LT; REAL_LT_MIN;
                   REAL_LT_INV_EQ];
      ALL_TAC] THEN
    ASM_CASES_TAC `(s:real) <= &1` THENL
     [SUBGOAL_THEN `min s (inv s) = s` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `min (s:real) t = s <=> s <= t`] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1:real` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `min s (inv s) = inv s` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `min s (t:real) = t <=> t <= s`] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1:real` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_INV; GSYM RPOW_POW; GSYM RPOW_NEG] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC]) in
  let IDELE_NORM_COMPOSE_LEVEL_MEASURABLE = prove
   (`!(k:A ring) m (g:real->real) t.
          number_field k /\ radon_measure (idele_topology k) m /\
          g real_continuous_on {s | &0 < s}
          ==> {x | x IN measure_carrier m /\ t < g(idele_norm k x)} IN
              measure_sets m`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `borel_in (idele_topology k)
        {x | x IN topspace(idele_topology k) /\
             t < (g:real->real)(idele_norm (k:A ring) x)}`
     (fun th -> ASM_SMT_TAC[th]) THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MP_TAC(ISPECL [`(g:real->real) o idele_norm (k:A ring)`;
                   `idele_topology (k:A ring)`; `euclideanreal`;
                   `{y:real | y > t}`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT] THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM; real_gt] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_IDELE_NORM_COMPOSE THEN ASM_REWRITE_TAC[]) in
  let REAL_MIN_INV_POW2_LEVEL_BAND = prove
   (`!N w t. &0 < N /\ &0 < t /\ t < w /\ w <= min N (inv N) pow 2
             ==> t < &1 /\ sqrt t <= N /\ N <= inv(sqrt t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `u = min N (inv N)` THEN
    SUBGOAL_THEN `&0 < u /\ u <= N /\ u <= inv N /\ u <= &1`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_INV_EQ; REAL_MIN_LE; REAL_LE_REFL] THEN
      ASM_CASES_TAC `(N:real) <= &1` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt t < u` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_LSQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`2`; `u:real`] REAL_POW_1_LE) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`sqrt t`; `inv (N:real)`] REAL_LT_INV2) THEN
      ASM_SIMP_TAC[REAL_INV_INV] THEN ASM_REAL_ARITH_TAC]) in
  prove
 (`!(k:A ring) m.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m
     ==> ?d. d IN measure_sets m /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                                m d /\
             !r. ?n. measure_real_integrable (restrict_measure m d)
                       (\a. min (idele_norm k a) (inv(idele_norm k a)) pow n *
                            idele_norm k a rpow r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`;
      `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`]
    IDELE_EXACT_FUNDAMENTAL_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool` (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC
      `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool` THEN
  SUBGOAL_THEN
      `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:real` THEN
  MP_TAC(SPEC `abs (r:real) + &2` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  MP_TAC(SPECL [`k:A ring`;
      `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`;
              `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool`]
    IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool). a
       IN d
            ==> a IN measure_carrier m /\ ring_unit (adele_ring k) a /\
                &0 < idele_norm k a`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `measure_carrier m =
       {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           | ring_unit (adele_ring k) x}`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL
        [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))measure_space`;
                `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->bool`]
      MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC
        `a:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
        `a:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[IDELE_NORM_POS];
    ALL_TAC] THEN
  ABBREV_TAC `f =
      \a:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool).
          min (idele_norm k a) (inv(idele_norm k a)) pow n *
                         idele_norm k a rpow r` THEN
  SUBGOAL_THEN
   `!a:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool). a
       IN d
            ==> &0 < f a /\
                f a <= min (idele_norm k a) (inv(idele_norm k a)) pow 2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "f" THEN
    MATCH_MP_TAC REAL_MIN_INV_POW_RPOW_BOUND THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t.
      {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          | x IN d /\ t <
              (f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->real) x} IN measure_sets m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
         | x IN d /\ t < f x} =
      d INTER {x | x IN measure_carrier m /\
                   t < (\s. min s (inv s) pow n * s rpow r) (idele_norm k x)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "f" THEN REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC
          `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)` THEN ASM_CASES_TAC
                  `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)) IN d` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IDELE_NORM_COMPOSE_LEVEL_MEASURABLE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
      MATCH_MP_TAC(REWRITE_RULE[ETA_AX]
        (ISPEC `\x:real. x` REAL_CONTINUOUS_ON_INV)) THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_ID; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==>
            {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool) | x IN d /\ t < f x} IN measure_finite m
                    /\
            measure_value m
                {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool) | x IN d /\ t < f x}
            <= (if t <= &1 then K * inv(sqrt t) else &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN ASM_CASES_TAC `&1 <= (t:real)` THENL
     [SUBGOAL_THEN
         `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool) | x IN d /\ (t:real) < f x} = {}` SUBST1_TAC
                 THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC
        `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`idele_norm k
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))`;
                `(f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->real) x`; `t:real`]
      REAL_MIN_INV_POW2_LEVEL_BAND) THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_FINITE_EMPTY; MEASURE_VALUE_EMPTY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; SQRT_POS_LE; REAL_LT_IMP_LE];
      SUBGOAL_THEN `&0 < sqrt t /\ &1 <= inv(sqrt t)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
    ASM_SIMP_TAC[SQRT_POS_LT] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ONCE_REWRITE_TAC[GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LT THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `bs =
       (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->bool) INTER
         {y | ring_unit (adele_ring k) y /\
              inv(inv(sqrt t)) <= idele_norm k y /\
              idele_norm k y <= inv(sqrt t)}` THEN
  SUBGOAL_THEN
      `(bs:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) IN measure_finite m` ASSUME_TAC THENL
   [EXPAND_TAC "bs" THEN
    MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
    ASM_REWRITE_TAC[REAL_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          | x IN d /\ (t:real) < f x} SUBSET bs` ASSUME_TAC THENL
   [EXPAND_TAC "bs" THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; REAL_INV_INV] THEN
    X_GEN_TAC
        `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`idele_norm k
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))`;
                `(f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->real) x`; `t:real`]
      REAL_MIN_INV_POW2_LEVEL_BAND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
      CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC
       `bs:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `measure_value m
      (bs:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "bs" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`restrict_measure m
      (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool)`;
              `f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  MP_TAC(ISPECL
      [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`;
              `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_POS_BOUND THEN
  EXISTS_TAC `\t. if t <= &1 then K * inv(sqrt t) else &0` THEN
  REWRITE_TAC[REAL_INTEGRABLE_INV_SQRT_CUTOFF] THEN BETA_TAC THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[MEASURE_VALUE_POS];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measure of d INTER band [a,b], 0 < a < b, is finite and > 0.     *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE = prove
 (`!(k:A ring) m d a b.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
     &0 < a /\ a < b
     ==> d INTER {x | ring_unit (adele_ring k) x /\
                      a <= idele_norm k x /\ idele_norm k x <= b}
         IN measure_finite m /\
         &0 < measure_value m
               (d INTER {x | ring_unit (adele_ring k) x /\
                             a <= idele_norm k x /\ idele_norm k x <= b})`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
  REWRITE_TAC[MEASURE_VALUE_POS] THEN DISCH_TAC) THEN
      (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `measure_carrier m =
      {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          | ring_unit (adele_ring k) x}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `left_invariant_measure (unit_group(adele_ring(k:A ring))) m`
       THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[left_invariant_measure]) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
      `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k) x}`
  ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `principal_ideles k subgroup_of unit_group(adele_ring(k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       z IN principal_ideles k /\ ring_unit (adele_ring k) x
              ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) z x) /\
                  idele_norm k (ring_mul (adele_ring k) z x) = idele_norm k x`
  ASSUME_TAC THENL
   [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit (adele_ring k)
        (z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM; principal_ideles;
                  IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_RING `a = &1 ==> a * b = b:real`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit k (q:A)` THEN SIMP_TAC[ring_unit];
      DISCH_THEN SUBST_ALL_TAC] THEN
    UNDISCH_TAC `ring_unit k (ring_0 k:A)` THEN REWRITE_TAC[RING_UNIT_0] THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN
    MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC]) THEN (SUBGOAL_THEN
        `!z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). z IN principal_ideles k ==> ring_unit
                (adele_ring k) z`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S =
      (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) INTER
                  {x | ring_unit (adele_ring k) x /\
                       a <= idele_norm k x /\ idele_norm k x <= b}` THEN
  SUBGOAL_THEN `measure_null m
      (S:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[measure_null]; ALL_TAC] THEN
  SUBGOAL_THEN
      `(S:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k) x}`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC]) THEN (ABBREV_TAC `U =
        {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | ring_unit (adele_ring k) x /\
                           a < idele_norm k x /\ idele_norm k x < b}` THEN
  MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `idele_topology(k:A ring)`;
                 `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))measure_space`;
                         `U:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)->bool`]
                                 HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC) THENL [(EXPAND_TAC "U" THEN
  MP_TAC(ISPECL [`idele_norm(k:A ring)`; `idele_topology(k:A ring)`;
                 `euclideanreal`; `real_interval(a,b)`]
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; TOPSPACE_IDELE_TOPOLOGY] THEN
  REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL; CONJ_ASSOC] THEN
  EXPAND_TAC "U" THEN REWRITE_TAC[CONJ_ASSOC]); (EXPAND_TAC "U" THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `(a + b) / &2`]
    EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
          STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
      `u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
          THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC); (MP_TAC(ISPEC
              `principal_ideles(k:A ring)` COUNTABLE_AS_IMAGE) THEN
  ASM_SIMP_TAC[COUNTABLE_PRINCIPAL_IDELES] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
      `f:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)`) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [fundamental_domain]) THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `n0:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
  EXISTS_TAC
   `(n0:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)->bool) UNION
    UNIONS {left_coset (unit_group(adele_ring k))
              (group_inv (unit_group(adele_ring k))
                  ((f:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)) i)) S |
            i IN (:num)}` THEN
  CONJ_TAC) THENL [(MATCH_MP_TAC MEASURE_NULL_UNION THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `i:num` THEN
  SUBGOAL_THEN `ring_unit (adele_ring k)
      ((f:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) i)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
      `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`;
                 `group_inv (unit_group(adele_ring k))
                     ((f:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)) i)`;
                 `S:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->bool`]
                         LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  STRIP_TAC THEN UNDISCH_TAC `measure_null m
      (S:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool)` THEN
  REWRITE_TAC[measure_null] THEN ASM_SIMP_TAC[]); (EXPAND_TAC "U" THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_UNIONS; IN_ELIM_THM] THEN
  X_GEN_TAC
      `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
          THEN STRIP_TAC THEN
  ASM_CASES_TAC
      `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) IN n0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
      `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
          o
    check (fun th -> free_in
        `n0:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool` (concl th))) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
          STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?i.
      (f:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) i = z` (X_CHOOSE_TAC `i:num`) THENL
   [UNDISCH_TAC
       `(z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)) IN IMAGE f (:num)` THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `left_coset (unit_group(adele_ring k))
               (group_inv (unit_group(adele_ring k))
                   ((f:num->((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)) i)) S` THEN
  CONJ_TAC THENL [EXISTS_TAC `i:num` THEN REWRITE_TAC[IN_UNIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
      `S:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool`;
                 `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)`;
                         `z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)`] IN_LEFT_COSET_INV) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "S" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC)]]);;

(* ------------------------------------------------------------------------- *)
(* The measure of the ideles x of d with e1 <= N x pow 2 * r <= e2 is a      *)
(* constant C > 0 independent of r > 0.                                      *)
(* ------------------------------------------------------------------------- *)
let EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_SQ_BAND_CONST =
  let REAL_SQRT_SCALE_BAND = prove
   (`!r e y. &0 < r /\ &0 < e /\ &0 <= y
             ==> (e <= y pow 2 * r <=> inv(sqrt r) * sqrt e <= y) /\
                 (y pow 2 * r <= e <=> y <= inv(sqrt r) * sqrt e)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `r:real` SQRT_POW_2) THEN MP_TAC(SPEC `e:real` SQRT_POW_2) THEN
    MP_TAC(SPEC `r:real` SQRT_POS_LT) THEN MP_TAC(SPEC `e:real` SQRT_POS_LT)
        THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SPEC_TAC(`sqrt r`,`s:real`) THEN SPEC_TAC(`sqrt e`,`q:real`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_POW_MUL; GSYM REAL_LE_SQUARE_ABS] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < (x:real) ==> abs x = x`;
                 REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
    REWRITE_TAC[REAL_ARITH `inv s * (q:real) = q * inv s`; GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]) in
  prove
 (`!(k:A ring) m d e1 e2.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
     &0 < e1 /\ e1 < e2
     ==> ?C. &0 < C /\
             !r. &0 < r
                 ==> d INTER {x | ring_unit (adele_ring k) x /\
                                  e1 <= idele_norm k x pow 2 * r /\
                                  idele_norm k x pow 2 * r <= e2}
                     IN measure_finite m /\
                     measure_value m
                      (d INTER {x | ring_unit (adele_ring k) x /\
                                    e1 <= idele_norm k x pow 2 * r /\
                                    idele_norm k x pow 2 * r <= e2}) = C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (e2:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
      THEN
  EXISTS_TAC
   `measure_value m
     (d INTER {x | ring_unit (adele_ring (k:A ring)) x /\
                   sqrt e1 <= idele_norm k x /\ idele_norm k x <= sqrt e2})`
                       THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
       `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool))measure_space`;
               `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool)->bool`;
                   `sqrt e1`; `sqrt e2`]
      IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE) THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_MONO_LT];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | ring_unit (adele_ring k) x /\
         e1 <= idele_norm k x pow 2 * r /\ idele_norm k x pow 2 * r <= e2} =
    {x | ring_unit (adele_ring (k:A ring)) x /\
         inv(sqrt r) * sqrt e1 <= idele_norm k x /\
         idele_norm k x <= inv(sqrt r) * sqrt e2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
       `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)` THEN
    ASM_CASES_TAC `ring_unit (adele_ring (k:A ring))
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:real`; `e1:real`; `idele_norm (k:A ring) x`]
      REAL_SQRT_SCALE_BAND) THEN
    MP_TAC(ISPECL [`r:real`; `e2:real`; `idele_norm (k:A ring) x`]
      REAL_SQRT_SCALE_BAND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV_EQ; SQRT_POS_LT];
    MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_SCALE THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ; SQRT_POS_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Integration over d against the norm: there is V > 0 such that for         *)
(* f >= 0 with f(y) / y integrable on (0,inf) the integral of f(N x) over    *)
(* d is V times that integral (the pushforward of m on d under log N is      *)
(* a Haar measure of R, hence V times Lebesgue measure; change of            *)
(* variables y = exp t).                                                     *)
(* ------------------------------------------------------------------------- *)
let EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL =
  let IDELE_FUNDAMENTAL_DOMAIN_NORM_PREIMAGE_SCALE = prove
   (`!(k:A ring) m d B c.
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
       &0 < c /\
       {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B} IN measure_sets m
       ==> {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
           IN measure_sets m /\
           (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
            IN measure_finite m <=>
            d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}
            IN measure_finite m) /\
           measure_value m
            (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN
                B}) =
           measure_value m
            (d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B})`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:real`] EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
        `u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` STRIP_ASSUME_TAC)) THEN
                (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                    [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `measure_carrier m =
        {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | ring_unit (adele_ring k) x}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `left_invariant_measure (unit_group(adele_ring(k:A ring))) m`
         THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[left_invariant_measure]) THEN
      REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k)
                x}`
    ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `principal_ideles k subgroup_of unit_group(adele_ring(k:A
        ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z
         x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool). z IN principal_ideles k /\ ring_unit
                 (adele_ring k) x
                ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) z x) /\
                    idele_norm k (ring_mul (adele_ring k) z x) = idele_norm k x`
    ASSUME_TAC THENL
     [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      SUBGOAL_THEN `ring_unit (adele_ring k)
          (z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
        REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM; principal_ideles;
                    IN_IMAGE] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL] THEN
      MATCH_MP_TAC(REAL_RING `a = &1 ==> a * b = b:real`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `ring_unit k (q:A)` THEN SIMP_TAC[ring_unit];
        DISCH_THEN SUBST_ALL_TAC] THEN
      UNDISCH_TAC `ring_unit k (ring_0 k:A)` THEN REWRITE_TAC[RING_UNIT_0] THEN
      UNDISCH_TAC `number_field (k:A ring)` THEN
      MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC]) THEN (SUBGOAL_THEN
          `!z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool). z IN principal_ideles k ==> ring_unit
                  (adele_ring k) z`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC]) THEN (SUBGOAL_THEN
     `!s
         x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool). s SUBSET {x | ring_unit (adele_ring k) x}
          ==> (x IN left_coset (unit_group(adele_ring k))
                     (ring_inv (adele_ring k) u) s <=>
               ring_unit (adele_ring k) x /\ ring_mul (adele_ring k) u x IN s)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `ring_unit (adele_ring k)
         (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))` THEN
      ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
           `s:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)->bool`;
                       `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)`;
                               `u:((A->real^2)->real^2)#
                                   ((A->bool)->(num->A->bool)#
                                       (num->A->bool)->bool)`]
                                           IN_LEFT_COSET_INV) THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[LEFT_COSET_AS_IMAGE; UNIT_GROUP; IN_IMAGE; NOT_EXISTS_THM]
            THEN
        X_GEN_TAC
            `y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)` THEN STRIP_TAC THEN
        UNDISCH_TAC `~ring_unit (adele_ring k)
            (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_unit (adele_ring k)
            (y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))` ASSUME_TAC THENL
         [UNDISCH_TAC
             `(s:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring
                     k) x}` THEN
          UNDISCH_TAC
              `(y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)) IN s` THEN SET_TAC[];
          ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]]];
      ALL_TAC]) THEN (ABBREV_TAC `E =
          {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ idele_norm k
                  x IN B}` THEN
    SUBGOAL_THEN
        `(E:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k) x}
                /\
                  d INTER E SUBSET {x | ring_unit (adele_ring k) x}`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN UNDISCH_TAC
       `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k) x}`
               THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
         | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B} =
      left_coset (unit_group(adele_ring k)) (ring_inv (adele_ring k) u) E`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC
         `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)` THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `ring_unit (adele_ring k)
          (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))` THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL];
      ALL_TAC]) THEN (SUBGOAL_THEN `ring_unit (adele_ring k) (ring_inv
          (adele_ring k)
              (u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))) /\
                  COUNTABLE(principal_ideles(k:A ring))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_INV; COUNTABLE_PRINCIPAL_IDELES]; ALL_TAC] THEN
    ABBREV_TAC `C = left_coset (unit_group(adele_ring k))
                      (ring_inv (adele_ring k) u)
                          (E:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                              (num->A->bool)->bool)->bool)` THEN
    SUBGOAL_THEN
        `(C:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN
      MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
          `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))measure_space`;
                     `ring_inv (adele_ring k)
                         (u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool))`;
                                 `E:((A->real^2)->real^2)#
                                     ((A->bool)->(num->A->bool)#
                                         (num->A->bool)->bool)->bool`]
        LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!z
        x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). z IN principal_ideles k /\ x IN C
                            ==> ring_mul (adele_ring k) z x IN C`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC
         `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)) IN C` THEN
      EXPAND_TAC "C" THEN ASM_SIMP_TAC[] THEN EXPAND_TAC "E" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `idele_norm k (ring_mul (adele_ring k) u
          (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))) IN B` THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A
        ring)`;
                   `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))measure_space`;
                           `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                               (num->A->bool)->bool)->bool`;
                   `ring_inv (adele_ring k)
                       (u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool))`]
      FUNDAMENTAL_DOMAIN_LEFT_COSET) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[UNIT_GROUP];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A
        ring)`;
                   `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))measure_space`;
                           `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                               (num->A->bool)->bool)->bool`;
                   `left_coset (unit_group(adele_ring k))
                      (ring_inv (adele_ring k) u)
                          (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                              (num->A->bool)->bool)->bool)`;
                                  `C:((A->real^2)->real^2)#
                                      ((A->bool)->(num->A->bool)#
                                          (num->A->bool)->bool)->bool`]
      FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ) THEN
    REWRITE_TAC[UNIT_GROUP] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN
     `left_coset (unit_group(adele_ring k)) (ring_inv (adele_ring k) u) d INTER
         C =
      left_coset (unit_group(adele_ring k)) (ring_inv (adele_ring k) u)
        ((d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) INTER E)`
    SUBST1_TAC THENL
     [EXPAND_TAC "C" THEN REWRITE_TAC[EXTENSION; IN_INTER] THEN
      X_GEN_TAC
          `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)` THEN ASM_SIMP_TAC[IN_INTER] THEN CONV_TAC
                  TAUT;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
        `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))measure_space`;
                   `ring_inv (adele_ring k)
                       (u:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool))`;
                               `(d:((A->real^2)->real^2)#
                                   ((A->bool)->(num->A->bool)#
                                       (num->A->bool)->bool)->bool) INTER E`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SIMP_TAC[])) in
  let IDELE_FUNDAMENTAL_DOMAIN_INVARIANT_MEASURABLE = prove
   (`!(k:A ring) m d E.
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
       E SUBSET {x | ring_unit (adele_ring k) x} /\
       (!z x. z IN principal_ideles k /\ x IN E
              ==> ring_mul (adele_ring k) z x IN E) /\
       d INTER E IN measure_sets m
       ==> E IN measure_sets m`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `measure_carrier m =
        {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | ring_unit (adele_ring k) x}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `left_invariant_measure (unit_group(adele_ring(k:A ring))) m`
         THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[left_invariant_measure]) THEN
      REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `principal_ideles k subgroup_of unit_group(adele_ring(k:A
        ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). z IN principal_ideles k
                          ==> ring_unit (adele_ring k) z /\
                              ring_inv (adele_ring k) z IN principal_ideles k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [fundamental_domain]) THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `n0:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool` STRIP_ASSUME_TAC)) THEN (SUBGOAL_THEN
     `E = (E INTER n0) UNION
          UNIONS (IMAGE (\z. left_coset (unit_group(adele_ring k))
                    (ring_inv (adele_ring k) z)
                        ((d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                            (num->A->bool)->bool)->bool) INTER E))
                  (principal_ideles k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; UNIONS_IMAGE; IN_ELIM_THM] THEN
      BETA_TAC THEN
      X_GEN_TAC
          `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)` THEN EQ_TAC THENL
       [DISCH_TAC THEN ASM_CASES_TAC
           `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)) IN n0` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_unit (adele_ring k)
            (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))` ASSUME_TAC THENL
         [UNDISCH_TAC
             `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)) IN E` THEN
          UNDISCH_TAC
              `(E:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring
                      k) x}` THEN
          SET_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC
            `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)` o check (fun th ->
          free_in
              `n0:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool` (concl th) && is_forall (concl
                      th))) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN
            `z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC
            `z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
                       `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)->bool) INTER E`;
                               `x:((A->real^2)->real^2)#
                                   ((A->bool)->(num->A->bool)#
                                       (num->A->bool)->bool)`;
                                           `z:((A->real^2)->real^2)#
                                               ((A->bool)->(num->A->bool)#
                                                   (num->A->bool)->bool)`]
          IN_LEFT_COSET_INV) THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[] THEN
          UNDISCH_TAC
              `(E:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring
                      k) x}` THEN
          SET_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[IN_INTER];
        DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
          (X_CHOOSE_THEN
              `z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)` STRIP_ASSUME_TAC)) THEN
        UNDISCH_TAC
            `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)) IN left_coset (unit_group (adele_ring k))
                       (ring_inv (adele_ring k) z) (d INTER E)` THEN
        REWRITE_TAC[LEFT_COSET_AS_IMAGE; UNIT_GROUP; IN_IMAGE; IN_INTER] THEN
        DISCH_THEN(X_CHOOSE_THEN
            `y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC]) THEN (MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC
         `n0:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
      ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_PRINCIPAL_IDELES] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC
          `z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
          `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))measure_space`;
                     `ring_inv (adele_ring k)
                         (z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool))`;
                                 `(d:((A->real^2)->real^2)#
                                     ((A->bool)->(num->A->bool)#
                                         (num->A->bool)->bool)->bool) INTER E`]
        LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_UNIT_INV] THEN
        UNDISCH_TAC
            `(E:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring
                    k) x}` THEN
        SET_TAC[];
        DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]])) in
  let IDELE_FUNDAMENTAL_DOMAIN_NORM_PREIMAGE_SCALE_EQ = prove
   (`!(k:A ring) m d B c.
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
       &0 < c
       ==> (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
            IN measure_sets m <=>
            d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}
            IN measure_sets m) /\
           (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
            IN measure_finite m <=>
            d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}
            IN measure_finite m) /\
           measure_value m
            (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN
                B}) =
           measure_value m
            (d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B})`,
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN (FIRST_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `measure_carrier m =
        {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | ring_unit (adele_ring k) x}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `left_invariant_measure (unit_group(adele_ring(k:A ring))) m`
         THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[left_invariant_measure]) THEN
      REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k)
                x}`
    ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `principal_ideles k subgroup_of unit_group(adele_ring(k:A
        ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z
         x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool). z IN principal_ideles k /\ ring_unit
                 (adele_ring k) x
                ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) z x) /\
                    idele_norm k (ring_mul (adele_ring k) z x) = idele_norm k x`
    ASSUME_TAC THENL
     [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      SUBGOAL_THEN `ring_unit (adele_ring k)
          (z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
        REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM; principal_ideles;
                    IN_IMAGE] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL] THEN
      MATCH_MP_TAC(REAL_RING `a = &1 ==> a * b = b:real`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `ring_unit k (q:A)` THEN SIMP_TAC[ring_unit];
        DISCH_THEN SUBST_ALL_TAC] THEN
      UNDISCH_TAC `ring_unit k (ring_0 k:A)` THEN REWRITE_TAC[RING_UNIT_0] THEN
      UNDISCH_TAC `number_field (k:A ring)` THEN
      MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC]) THEN (SUBGOAL_THEN
          `!z:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool). z IN principal_ideles k ==> ring_unit
                  (adele_ring k) z`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC]) THEN (SUBGOAL_THEN
     `!B'. d INTER
         {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ idele_norm k
                 x IN B'}
           IN measure_sets m
           ==> {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B'}
               IN measure_sets m`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_INVARIANT_MEASURABLE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`;
          `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SET_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[]];
      ALL_TAC]) THEN (ASM_CASES_TAC
     `d INTER
         {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ idele_norm k
                 x IN B}
      IN measure_sets m` THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))measure_space`;
                 `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->bool`;
                     `B:real->bool`; `c:real`]
        IDELE_FUNDAMENTAL_DOMAIN_NORM_PREIMAGE_SCALE) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN (SUBGOAL_THEN
     `~(d INTER
         {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ c *
                 idele_norm k x IN B}
        IN measure_sets m)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~(d INTER
           {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ idele_norm
                   k x IN B}
          IN measure_sets m)` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ c * idele_norm
               k x IN B}
        IN measure_sets m`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `{y:real | c * y IN B}`) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
          `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))measure_space`;
                  `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->bool`;
                     `{y:real | c * y IN B}`; `inv c:real`]
        IDELE_FUNDAMENTAL_DOMAIN_NORM_PREIMAGE_SCALE) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[REAL_LT_INV_EQ;
                   REAL_FIELD `&0 < c ==> c * (inv c * y) = y`] THEN
      STRIP_TAC THEN MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(d INTER
         {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ c *
                 idele_norm k x IN B}
        IN measure_finite m) /\
      ~(d INTER
          {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool) | ring_unit (adele_ring k) x /\ idele_norm k
                  x IN B}
        IN measure_finite m)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE])) in
  let LEFT_INVARIANT_PUSHFORWARD_LOG_IDELE_NORM = prove
   (`!(k:A ring) m d.
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
       ==> left_invariant_measure
            (group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y)))
            (pushforward_measure (\x. lift(log(idele_norm k x))) (:real^1)
              (restrict_measure m d))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_carrier(group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x +
         y))) =
      (:real^1) /\
      group_mul(group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))) =
      (\x y:real^1. x + y)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(fst(EQ_IMP_RULE(ISPEC
       `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
       (CONJUNCT2 group_tybij)))) THEN
      REWRITE_TAC[IN_UNIV] THEN
      ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `measure_carrier m =
        {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | ring_unit (adele_ring k) x}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `left_invariant_measure (unit_group(adele_ring(k:A ring))) m`
         THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[left_invariant_measure]) THEN
      REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring k)
                x}`
    ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
        [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))measure_space`;
                `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
        [`\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). lift(log(idele_norm k x))`; `(:real^1)`;
                   `restrict_measure m
                       (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)->bool)`] PUSHFORWARD_MEASURE)
                               THEN
    REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
    ABBREV_TAC `nu = pushforward_measure
        (\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). lift(log(idele_norm k x)))
                       (:real^1) (restrict_measure m d)` THEN
    ASM_REWRITE_TAC[left_invariant_measure; IN_UNIV] THEN
    X_GEN_TAC `a:real^1` THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    MP_TAC(ISPECL [`\y:real^1. a + y`; `(:real^1)`; `nu:(real^1)measure_space`]
      PUSHFORWARD_MEASURE) THEN
    REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_ELIM_THM]) THEN (SUBGOAL_THEN
     `!t.
         {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool) | x IN d /\ lift(log(idele_norm k x)) IN t} =
          d INTER {x | ring_unit (adele_ring k) x /\
                       idele_norm k x IN {y | &0 < y /\ lift(log y) IN t}} /\
          {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool) | x IN d /\ a + lift(log(idele_norm k x)) IN
                  t} =
          d INTER {x | ring_unit (adele_ring k) x /\
                       exp(drop a) * idele_norm k x IN
                       {y | &0 < y /\ lift(log y) IN t}}`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC
          `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)` THEN
      ASM_CASES_TAC
          `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)) IN d` THEN ASM_REWRITE_TAC[] THEN
      (SUBGOAL_THEN `ring_unit (adele_ring k)
          (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))` ASSUME_TAC THENL
       [UNDISCH_TAC
           `(x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)) IN d` THEN
        UNDISCH_TAC
            `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)->bool) SUBSET {x | ring_unit (adele_ring
                    k) x}` THEN
        SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_MUL; REAL_EXP_POS_LT; LOG_MUL;
                   LOG_EXP; LIFT_ADD; LIFT_DROP]);
      ALL_TAC]) THEN (FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
          REWRITE_TAC[INTER_SUBSET]) THEN (MP_TAC(GEN `B:real->bool` (ISPECL
     [`k:A ring`;
         `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))measure_space`;
                 `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->bool`; `B:real->bool`;
      `exp(drop(a:real^1))`] IDELE_FUNDAMENTAL_DOMAIN_NORM_PREIMAGE_SCALE_EQ))
          THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]))) in
  let PUSHFORWARD_LOG_IDELE_NORM_BOREL = prove
   (`!(k:A ring) m d s.
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
       borel_in (euclidean:(real^1)topology) s
       ==> s IN measure_sets
                (pushforward_measure (\x. lift(log(idele_norm k x))) (:real^1)
                  (restrict_measure m d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    MP_TAC(ISPECL
        [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))measure_space`;
                `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
        [`\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). lift(log(idele_norm (k:A ring) x))`;
                `(:real^1)`;
                   `restrict_measure m
                       (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)->bool)`] PUSHFORWARD_MEASURE)
                               THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_UNIV] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    SUBGOAL_THEN
     `continuous_map (idele_topology k,euclidean)
        (lift o (log o idele_norm (k:A ring)))` MP_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_IDELE_NORM_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`idele_topology (k:A ring)`; `euclidean:(real^1)topology`;
                   `lift o (log o idele_norm (k:A ring))`; `s:real^1->bool`]
      BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
         | x IN d /\ lift(log(idele_norm k x)) IN s} =
      d INTER {x | x IN topspace(idele_topology k) /\
                   lift(log(idele_norm k x)) IN s}`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
         [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))measure_space`;
                 `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SMT_TAC[]]) in
  let PUSHFORWARD_LOG_IDELE_NORM_COMPACT_FINITE = prove
   (`!(k:A ring) m d s.
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
       compact_in (euclidean:(real^1)topology) s
       ==> s IN measure_finite
                (pushforward_measure (\x. lift(log(idele_norm k x))) (:real^1)
                  (restrict_measure m d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))measure_space`;
                `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->bool`;
                   `s:real^1->bool`] PUSHFORWARD_LOG_IDELE_NORM_BOREL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[BOREL_IN_EUCLIDEAN] THEN MATCH_MP_TAC CLOSED_IMP_BOREL
         THEN
      MATCH_MP_TAC COMPACT_IMP_CLOSED THEN ASM_MESON_TAC[COMPACT_IN_EUCLIDEAN];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN
        `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    MP_TAC(ISPECL
        [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))measure_space`;
                `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
        [`\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). lift(log(idele_norm (k:A ring) x))`;
                `(:real^1)`;
                   `restrict_measure m
                       (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)->bool)`] PUSHFORWARD_MEASURE)
                               THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_UNIV] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED o
      REWRITE_RULE[COMPACT_IN_EUCLIDEAN]) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `d INTER
        {x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | ring_unit (adele_ring k) x /\
                    exp(--B) <= idele_norm k x /\ idele_norm k x <= exp B}` THEN
    ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE; REAL_EXP_POS_LT]
        THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC
        `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit (adele_ring k)
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL
         [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))measure_space`;
                 `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift(log(idele_norm k
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))))`) THEN
    ASM_REWRITE_TAC[NORM_LIFT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < idele_norm k
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` ASSUME_TAC THENL
     [ASM_SMT_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `idele_norm k
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) = exp(log(idele_norm k x))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[EXP_LOG]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC) in
  let PUSHFORWARD_LOG_IDELE_NORM_LEBESGUE_MULTIPLE = prove
   (`!(k:A ring) m d.
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
       ==> ?c. &0 < c /\
               !s. borel s
                   ==> (s IN measure_finite
                          (pushforward_measure (\x. lift(log(idele_norm k x)))
                             (:real^1) (restrict_measure m d)) <=>
                        measurable s) /\
                       measure_value
                          (pushforward_measure (\x. lift(log(idele_norm k x)))
                             (:real^1) (restrict_measure m d)) s =
                       c * measure_value lebesgue_measure s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))`;
      `euclidean:(real^1)topology`; `lebesgue_measure:(real^1)measure_space`;
      `pushforward_measure
          (\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool). lift(log(idele_norm (k:A ring) x)))
         (:real^1) (restrict_measure m d)`]
     LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LEBESGUE_MEASURE_HAAR; SECOND_COUNTABLE_EUCLIDEAN] THEN
      ASM_SIMP_TAC[LEFT_INVARIANT_PUSHFORWARD_LOG_IDELE_NORM;
                   PUSHFORWARD_LOG_IDELE_NORM_COMPACT_FINITE;
                   PUSHFORWARD_LOG_IDELE_NORM_BOREL];
      REWRITE_TAC[BOREL_IN_EUCLIDEAN; LEBESGUE_MEASURE_FINITE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:real` THEN
    ASM_CASES_TAC `(c:real) = &0` THENL
     [MATCH_MP_TAC(TAUT `F ==> p`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `interval[lift(log(&1)),lift(log(&2))]`) THEN
      ASM_SIMP_TAC[CLOSED_IMP_BOREL; CLOSED_INTERVAL; REAL_MUL_LZERO] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      SUBGOAL_THEN
          `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
       [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      MP_TAC(ISPECL
          [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))measure_space`;
                  `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
          [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))measure_space`;
                  `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->bool`] RESTRICT_MEASURE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
          [`\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool). lift(log(idele_norm (k:A ring) x))`;
                  `(:real^1)`;
                     `restrict_measure m
                         (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)->bool)`] PUSHFORWARD_MEASURE)
                                 THEN
      ASM_REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[SUBSET_UNIV] THEN
      SUBGOAL_THEN
       `{x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool) | x IN d /\
                 lift(log(idele_norm k x)) IN
                 interval[lift(log(&1)),lift(log(&2))]} =
        d INTER {x | ring_unit (adele_ring k) x /\
                     &1 <= idele_norm k x /\ idele_norm k x <= &2}`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `!d P Q.
             (!x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool). x IN d ==> (P x <=> Q x))
          ==> {x | x IN d /\ P x} = d INTER {x | Q x}`) THEN
        X_GEN_TAC
            `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_unit (adele_ring k)
            (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `&0 < idele_norm k
            (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))` ASSUME_TAC THENL
         [ASM_SMT_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
        ASM_SIMP_TAC[IN_INTERVAL_1; LIFT_DROP; LOG_MONO_LE; REAL_LT_01;
                     REAL_ARITH `&0:real < &2`];
        ALL_TAC] THEN
      REWRITE_TAC[INTER_SUBSET] THEN
      MP_TAC(ISPECL [`k:A ring`;
          `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))measure_space`;
                  `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->bool`;
                     `&1:real`; `&2:real`]
                         IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
          SMT_TAC[REAL_LT_REFL];
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `s:real^1->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1->bool`) THEN ASM_REWRITE_TAC[]]) in
  let MEASURE_LEBESGUE_MULTIPLE_EXTEND = prove
   (`!(nu:(real^N)measure_space) c.
       measure_carrier nu = (:real^N) /\
       (!s. borel s ==> s IN measure_sets nu) /\
       (!s. borel s
            ==> (s IN measure_finite nu <=> measurable s) /\
                measure_value nu s = c * measure_value lebesgue_measure s)
       ==> !s. lebesgue_measurable s
               ==> s IN measure_sets nu /\
                   (s IN measure_finite nu <=> measurable s) /\
                   measure_value nu s = c * measure_value lebesgue_measure s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `s:real^N->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LEBESGUE_MEASURABLE_ALMOST_FSIGMA) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:real^N->bool`; `n:real^N->bool`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LEBESGUE_MEASURABLE_ALMOST_GDELTA) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:real^N->bool`; `n':real^N->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `borel(f:real^N->bool) /\ borel(g DIFF f:real^N->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FSIGMA_IMP_BOREL; GDELTA_IMP_BOREL; BOREL_DIFF]; ALL_TAC]
         THEN
    SUBGOAL_THEN `negligible(g DIFF f:real^N->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
      EXISTS_TAC `n UNION n':real^N->bool` THEN
      ASM_REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_null nu (g DIFF f:real^N->bool)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_null] THEN
      ASM_SIMP_TAC[NEGLIGIBLE_IMP_MEASURABLE; LEBESGUE_MEASURE_VALUE;
                   MEASURE_EQ_0; REAL_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_null lebesgue_measure (g DIFF f:real^N->bool)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[LEBESGUE_MEASURE_NULL]; ALL_TAC] THEN
    SUBGOAL_THEN `f DIFF (g DIFF f) = s DIFF (g DIFF f:real^N->bool)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:(real^N)measure_space`; `f:real^N->bool`;
                   `s:real^N->bool`; `g DIFF f:real^N->bool`]
      MEASURE_NULL_DIFF_EQ) THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^N)measure_space`; `f:real^N->bool`;
                   `s:real^N->bool`; `g DIFF f:real^N->bool`]
      MEASURE_NULL_DIFF_EQ) THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURE_SETS; LEBESGUE_MEASURE_CARRIER; SUBSET_UNIV;
                 BOREL_IMP_LEBESGUE_MEASURABLE; LEBESGUE_MEASURE_FINITE]) in
  let MEASURE_REAL_INTEGRAL_LEBESGUE_MULTIPLE = prove
   (`!(nu:(real^N)measure_space) c h.
       measure_carrier nu = (:real^N) /\
       (!s. lebesgue_measurable s
            ==> s IN measure_sets nu /\
                (s IN measure_finite nu <=> measurable s) /\
                measure_value nu s = c * measure_value lebesgue_measure s) /\
       (!x. &0 <= h x) /\ measure_real_integrable lebesgue_measure h
       ==> measure_real_integrable nu h /\
           measure_real_integral nu h =
           c * measure_real_integral lebesgue_measure h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:real^N. abs((h:real^N->real) x) = h x` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `measure_real_integrable lebesgue_measure (h:real^N->real)` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    GEN_REWRITE_TAC LAND_CONV [measure_real_integrable] THEN
    ASM_REWRITE_TAC[LEBESGUE_MEASURE_CARRIER; LEBESGUE_MEASURE_FINITE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!t. &0 < t
          ==> {x:real^N | x IN (:real^N) /\ t < (h:real^N->real) x} IN
              measure_finite nu /\
              measure_value nu {x | x IN (:real^N) /\ t < h x} =
              c * measure_value lebesgue_measure
                    {x | x IN (:real^N) /\ t < h x}`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MEASURABLE_IMP_LEBESGUE_MEASURABLE];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[measure_real_integrable] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[measure_measurable] THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `u:real^1->bool` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `measure_measurable lebesgue_measure (lift o (h:real^N->real))` THEN
        REWRITE_TAC[measure_measurable; LEBESGUE_MEASURE_CARRIER;
                    LEBESGUE_MEASURE_SETS] THEN
        DISCH_THEN(MP_TAC o SPEC `u:real^1->bool`) THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
        EXISTS_TAC `\t. c * measure_value lebesgue_measure
                             {x:real^N | x IN (:real^N) /\ t < (h:real^N->real)
                                 x}` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[IN_ELIM_THM];
          MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[]]];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`nu:(real^N)measure_space`; `h:real^N->real`]
        MEASURE_REAL_INTEGRAL_POS) THEN
      MP_TAC(ISPECL [`lebesgue_measure:(real^N)measure_space`; `h:real^N->real`]
        MEASURE_REAL_INTEGRAL_POS) THEN
      ASM_REWRITE_TAC[LEBESGUE_MEASURE_CARRIER] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      TRANS_TAC EQ_TRANS
       `real_integral {t | &0 < t}
          (\t. c * measure_value lebesgue_measure
                     {x:real^N | x IN (:real^N) /\ t < h x})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[]]]) in
  let REAL_INTEGRAL_EXP_CHANGE_OF_VARIABLES = prove
   (`!f. (!y. &0 < y ==> &0 <= f y) /\
         (\y. f y * inv y) real_integrable_on {y | &0 < y}
         ==> (lift o (\u. f(exp(drop u)))) absolutely_integrable_on (:real^1) /\
             drop(integral (:real^1) (lift o (\u. f(exp(drop u))))) =
             real_integral {y | &0 < y} (\y. f y * inv y)`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`lift o (\y. f y * inv y) o drop`;
                   `\u:real^1. lift(exp(drop u))`; `exp`; `(:real^1)`;
                   `integral (IMAGE lift {y | &0 < y})
                      (lift o (\y. f y * inv y) o drop)`]
      HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_UNIV; IN_UNIV; LIFT_EQ; REAL_EXP_INJ;
                DROP_EQ] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:real^1` THEN REWRITE_TAC[WITHIN_UNIV] THEN
      MP_TAC(SPEC `drop x` HAS_REAL_DERIVATIVE_EXP) THEN
      REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; LIFT_DROP; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\u:real^1. lift(exp(drop u))) (:real^1) = IMAGE lift {y | &0 < y}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      X_GEN_TAC `v:real^1` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_TAC `u:real^1`) THEN
        EXISTS_TAC `exp(drop u)` THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
        DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `lift(log t)` THEN ASM_SIMP_TAC[LIFT_DROP; EXP_LOG]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x. abs(exp(drop x)) %
           (lift o (\y. f y * inv y) o drop) (lift(exp(drop x)))) =
      lift o (\u. f(exp(drop u)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; REAL_ABS_EXP; GSYM LIFT_CMUL;
                  LIFT_EQ] THEN
      X_GEN_TAC `x:real^1` THEN MP_TAC(SPEC `drop x` REAL_EXP_NZ) THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(lift o (\y. f y * inv y) o drop) absolutely_integrable_on
      IMAGE lift {y | &0 < y}`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_ON] THEN
      MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN
      ASM_SIMP_TAC[IN_ELIM_THM; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL]) in
  prove
 (`!(k:A ring) m d.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
     ==> ?V. &0 < V /\
             !f. (!y. &0 < y ==> &0 <= f y) /\
                 (\y. f y * inv y) real_integrable_on {y | &0 < y}
                 ==> measure_real_integrable (restrict_measure m d)
                       (\x. f(idele_norm k x)) /\
                     measure_real_integral (restrict_measure m d)
                       (\x. f(idele_norm k x)) =
                     V * real_integral {y | &0 < y} (\y. f y * inv y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`;
              `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool`]
    PUSHFORWARD_LOG_IDELE_NORM_LEBESGUE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `nu = pushforward_measure
       (\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool). lift(log(idele_norm (k:A ring) x)))
           (:real^1) (restrict_measure m d)` THEN
  SUBGOAL_THEN `measure_carrier nu = (:real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN
    MP_TAC(ISPECL
        [`\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool). lift(log(idele_norm (k:A ring) x))`;
                `(:real^1)`;
                   `restrict_measure m
                       (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)->bool)`] PUSHFORWARD_MEASURE)
                               THEN
    SIMP_TAC[IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. borel s ==> s IN measure_sets (nu:(real^1)measure_space)`
  ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN REWRITE_TAC[GSYM BOREL_IN_EUCLIDEAN] THEN
    ASM_MESON_TAC[PUSHFORWARD_LOG_IDELE_NORM_BOREL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`nu:(real^1)measure_space`; `c:real`]
    MEASURE_LEBESGUE_MULTIPLE_EXTEND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  X_GEN_TAC `f:real->real` THEN STRIP_TAC THEN
  MP_TAC(SPEC `f:real->real` REAL_INTEGRAL_EXP_CHANGE_OF_VARIABLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nu:(real^1)measure_space`; `c:real`;
                 `\u:real^1. (f:real->real)(exp(drop u))`]
    MEASURE_REAL_INTEGRAL_LEBESGUE_MULTIPLE) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_LEBESGUE;
               MEASURE_REAL_INTEGRAL_LEBESGUE; REAL_EXP_POS_LT] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
      [`\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool). lift(log(idele_norm (k:A ring) x))`;
              `(:real^1)`;
                 `restrict_measure m
                     (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)->bool)`;
                 `\u:real^1. (f:real->real)(exp(drop u))`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
      `(d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL
      [`m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space`;
              `d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool`]
    MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`restrict_measure m
      (d:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool)`;
                 `(\u:real^1. (f:real->real)(exp(drop u))) o
                  (\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool). lift(log(idele_norm (k:A ring)
                          x)))`;
                 `\x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool). (f:real->real)(idele_norm (k:A ring)
                         x)`;
                 `{}:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->bool`]
                         MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
  ASM_SIMP_TAC[MEASURE_NULL_EMPTY; NOT_IN_EMPTY; RESTRICT_MEASURE; o_THM;
               LIFT_DROP] THEN
  ANTS_TAC THENL
   [X_GEN_TAC
       `x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < idele_norm k
        (x:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))` (fun th -> SIMP_TAC[th; EXP_LOG]) THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;
