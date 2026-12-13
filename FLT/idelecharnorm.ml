(* ========================================================================= *)
(* The absolute value of a Hecke character, and the unitary characters of    *)
(* the ideles that are trivial on the norm-one ideles,                       *)
(* |x| = idele_norm k x:                                                     *)
(* - HECKE_CHARACTER_NORM_EQ_IDELE_NORM_RPOW: for a Hecke character chi of a *)
(*   number field k there is a real w with |chi x| = |x| rpow w for every    *)
(*   idele x;                                                                *)
(* - IDELE_CHARACTER_UNITARY_NORM_ONE_EQ_NORM_CPOW: a continuous unitary     *)
(*   character of the ideles that is 1 on the ideles of norm 1 is            *)
(*   norm_power_character k t for a real t.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "Multivariate/measure.ml";;
needs "FLT/heckechar.ml";;
needs "FLT/adelicfourier.ml";;

(* ------------------------------------------------------------------------- *)
(* |chi x| = |x| rpow w for a Hecke character chi. The local lemma is a      *)
(* copy of REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP of the library file          *)
(* Autoformalization/sarkovskii.ml (not loaded here).                        *)
(* ------------------------------------------------------------------------- *)
let HECKE_CHARACTER_NORM_EQ_IDELE_NORM_RPOW =
  let compact_lemma = prove
   (`!(V:real->bool) B.
          (!x. x IN V ==> &0 < x /\ x <= B) /\
          (!x y. x IN V /\ y IN V ==> x * y IN V) /\
          (!x. x IN V ==> inv x IN V)
          ==> !x. x IN V ==> x = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:real. x IN V /\ &1 < x ==> F` ASSUME_TAC THENL
     [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `!n. (x:real) pow n IN V` ASSUME_TAC THENL
       [INDUCT_TAC THEN REWRITE_TAC[real_pow] THENL
         [SUBGOAL_THEN `&1 = (x:real) * inv x` SUBST1_TAC THENL
           [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_RINV THEN
            ASM_MESON_TAC[REAL_LT_IMP_NZ];
            ASM_SIMP_TAC[]];
          ASM_SIMP_TAC[]];
        MP_TAC(SPECL [`x:real`; `B:real`] REAL_ARCH_POW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
        SUBGOAL_THEN `(x:real) pow n <= B` MP_TAC THENL
         [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC]];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      ASM_CASES_TAC `&1 < (x:real)` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(x:real) < &1` THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `inv x:real`) THEN
      ASM_SIMP_TAC[REAL_INV_1_LT]]) in
  let unit_lemma = prove
   (`!(k:A ring)
       (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool)->complex).
          number_field k /\ hecke_character k chi
          ==> chi(ring_1 (adele_ring k)) = Cx(&1) /\
              idele_norm k (ring_1 (adele_ring k)) = &1 /\
              !x. ring_unit (adele_ring k) x
                  ==> chi(ring_inv (adele_ring k) x) = inv(chi x) /\
                      idele_norm k (ring_inv (adele_ring k) x) =
                      inv(idele_norm k x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (ring_1 (adele_ring k))
               (ring_1 (adele_ring (k:A ring))) = ring_1 (adele_ring k)`
    ASSUME_TAC THENL [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HECKE_CHARACTER]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
    SUBGOAL_THEN
        `(chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex) (ring_1 (adele_ring k)) = Cx(&1)` ASSUME_TAC
                THENL
     [MATCH_MP_TAC(COMPLEX_RING
       `~(z = Cx(&0)) /\ z = z * z ==> z = Cx(&1)`) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_1];
        FIRST_ASSUM(MP_TAC o SPECL [`ring_1 (adele_ring (k:A ring))`;
                                    `ring_1 (adele_ring (k:A ring))`]) THEN
        REWRITE_TAC[RING_UNIT_1] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `idele_norm k (ring_1 (adele_ring (k:A ring))) = &1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_RING `~((n:real) = &0) /\ n = n * n ==> n = &1`) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[IDELE_NORM_POS; RING_UNIT_1; REAL_LT_IMP_NZ];
        MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`;
                       `ring_1 (adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
        ASM_REWRITE_TAC[RING_UNIT_1]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC
        `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (ring_inv (adele_ring k)
         (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
             bool))) /\
      ring_mul (adele_ring k) x (ring_inv (adele_ring k) x) =
      ring_1 (adele_ring k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV];
        ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(COMPLEX_FIELD
       `~(a = Cx(&0)) /\ a * b = Cx(&1) ==> b = inv a`) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o SPECL
          [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool)`; `ring_inv (adele_ring k)
                  (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                      A->bool)->bool))`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      MATCH_MP_TAC(REAL_FIELD `~(a = &0) /\ a * b = &1 ==> b = inv a`) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_NZ];
        MP_TAC(ISPECL [`k:A ring`;
            `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool)`; `ring_inv (adele_ring k)
                    (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool))`]
          IDELE_NORM_MUL) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]]) in
  let norm_one_lemma = prove
   (`!(k:A ring)
       (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool)->complex).
          number_field k /\ hecke_character k chi
          ==> !x. ring_unit (adele_ring k) x /\ idele_norm k x = &1
                  ==> norm(chi x) = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `(chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex)`] unit_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HECKE_CHARACTER]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
    FIRST_ASSUM(X_CHOOSE_THEN
        `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool)->bool` STRIP_ASSUME_TAC o
      MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
    SUBGOAL_THEN `compact_in euclideanreal (IMAGE (\x.
        norm((chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex) x)) w)`
    MP_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `idele_topology (k:A ring)`
         THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_NORM];
      REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL; MBOUNDED_REAL_EUCLIDEAN_METRIC;
                  REAL_BOUNDED_POS; FORALL_IN_IMAGE; REAL_ABS_NORM] THEN
      DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`IMAGE (\x.
         norm((chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool)->complex) x))
             {x | ring_unit (adele_ring k) x /\ idele_norm (k:A ring) x = &1}`;
      `B:real`] compact_lemma) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC
         `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
             bool)` THEN STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_NZ] THEN
      SUBGOAL_THEN `?y. ring_unit k y /\
                        ring_mul (adele_ring k) (adele_map k y)
                            (x:((A->complex)->complex)#((A->bool)->(num->A->
                                bool)#(num->A->bool)->bool)) IN w`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `adele_map k (y:A) IN principal_ideles k` ASSUME_TAC THENL
       [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
           ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
          `(chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool)->complex) (ring_mul (adele_ring k) (adele_map k y)
                  x) = chi x`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP; COMPLEX_MUL_LID]; ASM_SMT_TAC[]];
      MAP_EVERY X_GEN_TAC
          [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool)`;
                  `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                      A->bool)->bool)`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_mul (adele_ring k) x
          (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))` THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; COMPLEX_NORM_MUL] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC
          `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool)` THEN STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_inv (adele_ring k)
          (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))` THEN
      ASM_SIMP_TAC[RING_UNIT_INV; COMPLEX_NORM_INV; REAL_INV_1]]) in
  let rpow_lemma = prove
   (`!g:real->real.
          (!x y. &0 < x /\ &0 < y ==> g(x * y) = g x * g y) /\
          (!x. &0 < x ==> &0 < g x) /\
          g real_continuous_on {x | &0 < x}
          ==> ?s. !x. &0 < x ==> g x = x rpow s`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `\v. log((g:real->real)(exp v))`
      REAL_CONTINUOUS_ADDITIVE_IMP_LINEAR) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(\v. log((g:real->real)(exp v))) = log o (g o exp)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
          REWRITE_TAC[REAL_CONTINUOUS_ON_EXP] THEN
          MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
          EXISTS_TAC `{x:real | &0 < x}` THEN
          ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              REAL_EXP_POS_LT];
          MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN
          REWRITE_TAC[FORALL_IN_IMAGE; o_THM; IN_UNIV] THEN
          ASM_SIMP_TAC[REAL_EXP_POS_LT]];
        REWRITE_TAC[REAL_EXP_ADD] THEN
        ASM_SIMP_TAC[REAL_EXP_POS_LT; LOG_MUL]];
      DISCH_THEN(fun th ->
        EXISTS_TAC `log((g:real->real)(exp(&1)))` THEN
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`log x`; `&1:real`] th)) THEN
      REWRITE_TAC[REAL_MUL_RID] THEN ASM_SIMP_TAC[EXP_LOG; rpow] THEN
      DISCH_THEN(MP_TAC o AP_TERM `exp`) THEN
      ASM_SIMP_TAC[EXP_LOG] THEN MESON_TAC[REAL_MUL_SYM]]) in
  let lemma = prove
   (`!f s.
          f real_continuous_on s <=>
          continuous_map
           (subtopology euclideanreal s,euclideanreal) f`,
    (* Multivariate/realanalysis.ml *)
    ACCEPT_TAC REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP) in
  prove
   (`!(k:A ring)
       (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool)->complex).
          number_field k /\ hecke_character k chi
          ==> ?w. !x. ring_unit (adele_ring k) x
                          ==> norm(chi x) = idele_norm k x rpow w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `(chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex)`] unit_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HECKE_CHARACTER]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
    FIRST_ASSUM(X_CHOOSE_THEN
        `s:real->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)` STRIP_ASSUME_TAC o
      MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
    SUBGOAL_THEN `!r. &0 < r ==> ring_unit (adele_ring k)
        ((s:real->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)) r)`
    ASSUME_TAC THENL
     [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
          THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING;
                   REAL_RING_CLAUSES; IN_UNIV; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y /\
            idele_norm k x = idele_norm k y
            ==> norm((chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)->complex) x) = norm(chi y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `ring_mul (adele_ring k) x (ring_inv (adele_ring k)
          (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool)))`
       (MATCH_MP norm_one_lemma (CONJ (ASSUME `number_field (k:A ring)`)
                                (ASSUME `hecke_character (k:A ring)
                                    (chi:((A->complex)->complex)#((A->bool)->
                                        (num->A->bool)#(num->A->bool)->bool)->
                                            complex)`)))) THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; IDELE_NORM_MUL;
          COMPLEX_NORM_MUL;
                   COMPLEX_NORM_INV; REAL_MUL_RINV; IDELE_NORM_POS;
                   REAL_LT_IMP_NZ] THEN
      SUBGOAL_THEN
          `~(norm((chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)->complex) y) = &0)` MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_NORM_ZERO]; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\r.
        norm((chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex)
                ((s:real->((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)) r))` rpow_lemma) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`r:real`; `t:real`] THEN STRIP_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `norm((chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
             A->bool)->bool)->complex)
                 ((s:real->((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)) (r * t))) =
          norm(chi(ring_mul (adele_ring k) (s r) (s t)))`
        SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_LT_MUL];
          ASM_SIMP_TAC[COMPLEX_NORM_MUL]];
        X_GEN_TAC `r:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[COMPLEX_NORM_NZ];
        REWRITE_TAC[lemma] THEN MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
        SUBGOAL_THEN `(\r.
            (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool)->complex)
                    ((s:real->((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool)) r)) = chi o s` SUBST1_TAC
                            THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_TAC `w:real`) THEN EXISTS_TAC `w:real` THEN
      X_GEN_TAC
          `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool)` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `norm((chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)->complex)
               ((s:real->((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool)) (idele_norm (k:A ring)
                       (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)))))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IDELE_NORM_POS];
        FIRST_X_ASSUM(MP_TAC o SPEC `idele_norm k
            (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))`) THEN
        ASM_SIMP_TAC[IDELE_NORM_POS]]]);;
