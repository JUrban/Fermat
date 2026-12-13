(* ========================================================================= *)
(* The standard local additive character under the local trace.  For         *)
(* number fields k, l, a ring homomorphism h : k -> l, a nonzero prime p of  *)
(* k and a prime P of l with IMAGE h p SUBSET P, Kp and LP are the           *)
(* completions (fraction fields of the adic completions of the rings of      *)
(* integers), hp = adic_completion_field_hom (...) h p P and Tr is the       *)
(* algebra trace from LP to Kp along hp.                                     *)
(*                                                                           *)
(* STANDARD_LOCAL_CHARACTER_TRACE: standard_local_character l P x =          *)
(* standard_local_character k p (Tr x) for x in LP.                          *)
(*                                                                           *)
(* ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_UNRAMIFIED: if P has    *)
(* ramification index 1 over p, the two standard local characters have the   *)
(* same additive_character_level, for the normalized absolute values nv of   *)
(* Kp and nw of LP and elements p0, P0 with nv p0 = 1 / N(p) and             *)
(* nw P0 = 1 / N(P).                                                         *)
(* ========================================================================= *)

needs "FLT/tatelocal_conductor.ml";;

(* The local lemmas SLC342_INF to SLC344_TRL are the steps of the proof.     *)
(* TOWER344 is a copy of ADIC_COMPLETION_FIELD_HOM_TOWER of                  *)
(* FLT/ideleclass_pgroup.ml (that file is not loaded here).                  *)

let STANDARD_LOCAL_CHARACTER_TRACE =
  let SLC342_INF = prove
   (`!(k:A ring).
       cproduct (complex_embeddings (subfield_generated k {}))
        (\g. cexp(Cx(&2 * pi) * ii *
                  Cx(Re(RESTRICTION (complex_embeddings (subfield_generated k
                      {}))
                         (\g. vsum (ring_homomorphism_extensions
                                     (subfield_generated k {},k,complex_ring) (I,g))
                                   (ring_0(infinite_adele_ring k))) g)))) =
       Cx(&1)`,
    GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `g:A->complex` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `vsum (ring_homomorphism_extensions (subfield_generated k {},k,complex_ring)
             (I,g:A->complex)) (ring_0(infinite_adele_ring k)) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `f:A->complex` THEN
      REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0; INFINITE_ADELE_RING; RESTRICTION] THEN
      ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM];
      REWRITE_TAC[RE_CX; COMPLEX_MUL_RZERO; CEXP_0]]) in
  let SLC343_ELL = prove
   (`!(k:A ring) p.
       number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
           {ring_0(ring_of_integers k)})
       ==> number_field (subfield_generated k {}) /\
           ring_homomorphism(subfield_generated k {},k) I /\
           prime_ideal (ring_of_integers(subfield_generated k {}))
            {x | x IN ring_carrier(ring_of_integers(subfield_generated k {})) /\ x IN p} /\
           ~({x | x IN ring_carrier(ring_of_integers(subfield_generated k
               {})) /\ x IN p} =
             {ring_0(ring_of_integers(subfield_generated k {}))}) /\
           IMAGE I {x | x IN ring_carrier(ring_of_integers(subfield_generated k
               {})) /\ x IN p}
           SUBSET p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
        `I:A->A`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED;
        RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM]) in
  let SLC343_SUM = prove
   (`!(k:A ring) p y l1.
       number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
           {ring_0(ring_of_integers k)}) /\
       y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k)
           p)) /\
       prime_ideal (ring_of_integers(subfield_generated k {})) l1 /\
       ~(l1 = {ring_0(ring_of_integers(subfield_generated k {}))})
       ==> ring_sum (fraction_ring(adic_completion_ring
           (ring_of_integers(subfield_generated k {})) l1))
            {P | prime_ideal (ring_of_integers k) P /\ IMAGE I l1 SUBSET P}
            (\P. algebra_trace
                  (fraction_ring(adic_completion_ring
                      (ring_of_integers(subfield_generated k {})) l1),
                   fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  (adic_completion_field_hom
                    (ring_of_integers(subfield_generated k {}),ring_of_integers k) I l1 P)
                  (RESTRICTION {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                      {ring_0(ring_of_integers k)})}
                    (\P. if P = p then y
                         else ring_0(fraction_ring(adic_completion_ring
                             (ring_of_integers k) P))) P)) =
           if l1 = {x | x IN ring_carrier(ring_of_integers(subfield_generated k
               {})) /\ x IN p}
           then algebra_trace
                  (fraction_ring(adic_completion_ring
                      (ring_of_integers(subfield_generated k {})) l1),
                   fraction_ring(adic_completion_ring (ring_of_integers k) p))
                  (adic_completion_field_hom
                    (ring_of_integers(subfield_generated k {}),ring_of_integers k) I l1 p) y
           else ring_0(fraction_ring(adic_completion_ring
                         (ring_of_integers(subfield_generated k {}))
                             l1))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[]
        THEN STRIP_TAC THEN
    SUBGOAL_THEN `!r:A ring. ring_0(ring_of_integers r) = ring_0 r`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (fraction_ring(adic_completion_ring
         (ring_of_integers(subfield_generated k {})) l1))
       {P | prime_ideal (ring_of_integers k) P /\ IMAGE I l1 SUBSET P}
       (\P. if P = p
            then algebra_trace
                  (fraction_ring(adic_completion_ring
                      (ring_of_integers(subfield_generated k {})) l1),
                   fraction_ring(adic_completion_ring (ring_of_integers k) p))
                  (adic_completion_field_hom
                    (ring_of_integers(subfield_generated k {}),ring_of_integers k) I l1 p) y
            else ring_0(fraction_ring(adic_completion_ring
                         (ring_of_integers(subfield_generated (k:A ring) {})) l1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `P:A->bool` THEN
         REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
          `I:A->A`; `l1:A->bool`;
        `P:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ALGEBRA_TRACE_0 THEN
          ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; ALGEBRA_TRACE_NORM_IN_CARRIER]
          THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
          `I:A->A`; `l1:A->bool`;
        `p:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; DISCH_THEN
          SUBST1_TAC] THEN
      REWRITE_TAC[I_THM] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          MESON_TAC[]]) in
  let SLC343_PRIME =
    let Z0 = prove
     (`!r:A ring. ring_0(fraction_ring r) IN
      IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
      GEN_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_0(r:A ring)` THEN
      REWRITE_TAC[RING_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `{a | ring_regular (r:A ring) a}`]
        RING_HOMOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])) in
    let LOCAL_POINT = prove
     (`!(k:A ring) p y.
      prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
          /\
      y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k)
        p))
      ==> (ring_0(infinite_adele_ring k),
           RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0(ring_of_integers k)})}
            (\P. if P = p then y
                 else ring_0(fraction_ring(adic_completion_ring
                     (ring_of_integers
                   k) P))))
          IN ring_carrier(adele_ring k)`,
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
      REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN
      (CONJ_TAC THENL
         [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
          X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:A->bool}` THEN
          REWRITE_TAC[FINITE_SING; SUBSET; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `P:A->bool`
            THEN
          REWRITE_TAC[IN_ELIM_THM] THEN ASM_CASES_TAC `P:A->bool = p` THEN
            ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC
              THEN
          ASM_REWRITE_TAC[Z0]])) in
    prove
   (`!(k:A ring) p y.
       number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
           {ring_0(ring_of_integers k)}) /\
       y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k)
           p))
       ==> standard_local_character k p y =
           standard_local_character (subfield_generated k {})
            {x | x IN ring_carrier(ring_of_integers(subfield_generated k {})) /\ x IN p}
            (algebra_trace
              (fraction_ring(adic_completion_ring
                  (ring_of_integers(subfield_generated k {}))
                 {x | x IN ring_carrier(ring_of_integers(subfield_generated k
                     {})) /\ x IN p}),
               fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (adic_completion_field_hom (ring_of_integers(subfield_generated k
                  {}),ring_of_integers k) I
                 {x | x IN ring_carrier(ring_of_integers(subfield_generated k
                     {})) /\ x IN p} p)
              y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[]
        THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `subfield_generated (subfield_generated k {})
         {} =
      subfield_generated (k:A ring) {}` ASSUME_TAC THENL
     [SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN; SING_SUBSET; EMPTY_SUBSET;
               RING_0] THEN
         REWRITE_TAC[SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[standard_local_character; standard_adelic_character] THEN
        ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ADELIC_TRACE_RATIONAL; LOCAL_POINT;
        ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    REWRITE_TAC[adelic_trace; rational_adelic_character] THEN BINOP_TAC THENL
     [REWRITE_TAC[SLC342_INF] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
         CPRODUCT_EQ_1 THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0; INFINITE_ADELE_RING; RESTRICTION] THEN
      ASM_REWRITE_TAC[RE_CX; COMPLEX_MUL_RZERO; CEXP_0];
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `l1:A->bool` THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [RESTRICTION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[SLC343_SUM] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]]) in
  let SLC343_PSC_ISO = prove
   (`!(q1:A ring) (q2:B ring) f p1 p2 g z.
       field q1 /\ ring_homomorphism(q1,q2) f /\
       p1 = {x | x IN ring_carrier(ring_of_integers q1) /\ f x IN p2} /\
       ring_homomorphism(fraction_ring(adic_completion_ring (ring_of_integers
           q1) p1),
                         fraction_ring(adic_completion_ring (ring_of_integers
                             q2) p2)) g /\
       (!u. u IN ring_carrier(fraction_ring(adic_completion_ring
           (ring_of_integers q1) p1))
            ==> (g u IN IMAGE (ring_fractionate (adic_completion_ring
                (ring_of_integers q2) p2)
                                {b | ring_regular (adic_completion_ring
                                    (ring_of_integers q2) p2) b})
                              (ring_carrier(adic_completion_ring
                                  (ring_of_integers q2) p2)) <=>
                 u IN IMAGE (ring_fractionate (adic_completion_ring
                     (ring_of_integers q1) p1)
                              {b | ring_regular (adic_completion_ring
                                  (ring_of_integers q1) p1) b})
                            (ring_carrier(adic_completion_ring (ring_of_integers
                                q1) p1)))) /\
       (!x. x IN ring_carrier q1
            ==> finite_adele_map (ring_of_integers q1,q1) I x p1 IN
                ring_carrier(fraction_ring(adic_completion_ring
                    (ring_of_integers q1) p1)) /\
                g(finite_adele_map (ring_of_integers q1,q1) I x p1) =
                finite_adele_map (ring_of_integers q2,q2) I (f x) p2) /\
       z IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
           q1) p1))
       ==> padic_standard_character q2 p2 (g z) = padic_standard_character q1 p1
           z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!l. ring_of_num (q2:B ring) l IN p2 <=> ring_of_num (q1:A
        ring) l IN p1` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`q1:A ring`; `&l:int`]
         RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `p1:A->bool`
                            then SUBST1_TAC th else failwith "p1") THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th)
        = `p1:A->bool`)) THEN
    SUBGOAL_THEN
     `!r:A. r IN ring_carrier q1
            ==> (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers
                (q2:B ring)) p2))
                  ((g:((num->A->bool)#(num->A->bool)->bool)->((num->B->
                      bool)#(num->B->bool)->bool)) z)
                  (finite_adele_map (ring_of_integers q2,q2) I ((f:A->B) r)
                      (p2:B->bool)) IN
                 IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
                     q2) p2)
                         {b | ring_regular (adic_completion_ring
                             (ring_of_integers q2) p2) b})
                       (ring_carrier(adic_completion_ring (ring_of_integers q2)
                           p2)) <=>
                 ring_sub (fraction_ring(adic_completion_ring (ring_of_integers
                     q1) p1)) z
                  (finite_adele_map (ring_of_integers q1,q1) I r p1) IN
                 IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
                     q1) p1)
                         {b | ring_regular (adic_completion_ring
                             (ring_of_integers q1) p1) b})
                       (ring_carrier(adic_completion_ring (ring_of_integers q1)
                           p1)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `r:A` THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `r:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_SUB]);
      ALL_TAC] THEN
    REWRITE_TAC[padic_standard_character] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV)
        THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        type_of(fst(dest_forall(concl th))) = `:num`
                          then REWRITE_TAC[th] else failwith "n") THEN
    ABBREV_TAC `l0 = @l. prime l /\ ring_of_num (q1:A ring) l IN p1` THEN
    SUBGOAL_THEN
     `!a n. ring_div q2 (ring_of_int q2 a) (ring_pow q2 (ring_of_num (q2:B ring)
         l0) n) =
            f(ring_div q1 (ring_of_int q1 a) (ring_pow q1 (ring_of_num (q1:A
                ring) l0) n))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN MP_TAC(ISPECL [`q1:A ring`; `q2:B ring`; `f:A->B`]
         FIELD_HOMOMORPHISM_DIV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> SIMP_TAC[th; RING_OF_INT; RING_POW; RING_OF_NUM])
          THEN
      MP_TAC(ISPECL [`q1:A ring`; `q2:B ring`; `f:A->B`]
          RING_HOMOMORPHISM_RING_OF_INT) THEN
      MP_TAC(ISPECL [`q1:A ring`; `q2:B ring`; `f:A->B`] RING_HOMOMORPHISM_POW)
          THEN
      MP_TAC(ISPECL [`q1:A ring`; `q2:B ring`; `f:A->B`]
          RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
        ABS_TAC THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[RING_DIV;
        RING_OF_INT; RING_POW; RING_OF_NUM]) in
  let SLC343_RAT =
    let Z0 = prove
     (`!r:A ring. ring_0(fraction_ring r) IN
      IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
      GEN_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_0(r:A ring)` THEN
      REWRITE_TAC[RING_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `{a | ring_regular (r:A ring) a}`]
        RING_HOMOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])) in
    let LOCAL_POINT = prove
     (`!(k:A ring) p y.
      prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
          /\
      y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k)
        p))
      ==> (ring_0(infinite_adele_ring k),
           RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0(ring_of_integers k)})}
            (\P. if P = p then y
                 else ring_0(fraction_ring(adic_completion_ring
                     (ring_of_integers
                   k) P))))
          IN ring_carrier(adele_ring k)`,
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
      REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN
      (CONJ_TAC THENL
         [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
          X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:A->bool}` THEN
          REWRITE_TAC[FINITE_SING; SUBSET; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `P:A->bool`
            THEN
          REWRITE_TAC[IN_ELIM_THM] THEN ASM_CASES_TAC `P:A->bool = p` THEN
            ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC
              THEN
          ASM_REWRITE_TAC[Z0]])) in
    prove
   (`!(q:A ring) p s.
       number_field q /\ subfield_generated q {} = q /\
       prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)})
           /\
       s IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
           p))
       ==> standard_local_character q p s =
           rational_adelic_character q
            (ring_0(infinite_adele_ring q),
             RESTRICTION {P | prime_ideal (ring_of_integers q) P /\ ~(P =
                 {ring_0(ring_of_integers q)})}
              (\P. if P = p then s else
                  ring_0(fraction_ring(adic_completion_ring (ring_of_integers q)
                      P))))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[standard_local_character;
        standard_adelic_character] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ADELIC_TRACE_RATIONAL; LOCAL_POINT]) in
  let SLC344_QISO = prove
   (`!(k:A ring) (l:B ring) (h:A->B).
       field k /\ field l /\ ring_homomorphism(k,l) h
       ==> ring_isomorphism(subfield_generated k {},
                            subfield_generated l {}) h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `subfield_generated (k:A ring) {}`; `l:B ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
        RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; SING_SUBSET;
                 EMPTY_SUBSET; RING_0])
                     in
  let SLC344_PSC_HISO =
    let INJ344 = prove
     (`!(f:C->D) s t x.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ t SUBSET s /\ x IN s
        ==> (f x IN IMAGE f t <=> x IN t)`,
      SET_TAC[]) in
    prove
   (`!(q1:A ring) (q2:B ring) (h:A->B) (P:A->bool) z.
       number_field q1 /\ number_field q2 /\ ring_isomorphism(q1,q2) h /\
       prime_ideal (ring_of_integers q1) P /\ ~(P = {ring_0(ring_of_integers
           q1)}) /\
       z IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
           q1) P))
       ==> padic_standard_character q2 (IMAGE h P)
            (adic_completion_field_hom (ring_of_integers q1,ring_of_integers q2)
                h
              P (IMAGE h P) z) =
           padic_standard_character q1 P z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_isomorphism(ring_of_integers q1:A ring,ring_of_integers
        q2:B ring) h`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_ISOMORPHISM_RING_OF_INTEGERS]; ALL_TAC]
        THEN
    MP_TAC(ISPEC `q1:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    MP_TAC(ISPEC `q2:B ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers q1:A ring`; `ring_of_integers q2:B ring`;
        `h:A->B`]
      RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers q1:A ring`; `ring_of_integers q2:B ring`;
        `h:A->B`;
                   `P:A->bool`; `IMAGE (h:A->B) P`]
                       ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (ASSUME_TAC o SYM))) THEN
    SUBGOAL_THEN
     `IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers (q1:A
         ring)) P)
              {a | ring_regular (adic_completion_ring (ring_of_integers q1) P)
                  a})
            (ring_carrier(adic_completion_ring (ring_of_integers q1) P)) SUBSET
      ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q1) P))`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; fraction_ring] THEN
      SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_MULTSYS_REGULAR];
      ALL_TAC] THEN
    MATCH_MP_TAC SLC343_PSC_ISO THEN EXISTS_TAC `h:A->B` THEN
        REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC INJ344 THEN
      EXISTS_TAC `ring_carrier(fraction_ring(adic_completion_ring
                   (ring_of_integers (q1:A ring)) (P:A->bool)))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM o
        check (fun th -> is_comb(rand(concl th)) &&
                         name_of(fst(strip_comb(rand(concl th)))) =
                             "adic_completion_field_hom")) THEN
      REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers q1:A ring`; `q1:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers q1:A ring`; `ring_of_integers q2:B ring`;
        `h:A->B`;
                   `finite_adele_map (ring_of_integers q1,q1) (I:A->A) x`;
                   `P:A->bool`; `IMAGE (h:A->B) P`]
                       FINITE_ADELE_TRANSPORT_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN MATCH_MP_TAC FINITE_ADELE_TRANSPORT_MAP THEN
    ASM_SIMP_TAC[I_THM; RING_ISOMORPHISM_IMP_HOMOMORPHISM]) in
  let SLC344_RAT_ISO =
    let INF344 = prove
     (`!(q:A ring).
         cproduct (complex_embeddings q)
          (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(ring_0(infinite_adele_ring q) g))))
              =
         Cx(&1)`,
      GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `g:A->complex` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
      REWRITE_TAC[RE_CX; COMPLEX_MUL_RZERO; CEXP_0]) in
    prove
   (`!(q1:A ring) (q2:B ring) (h:A->B) (p:A->bool) s.
       number_field q1 /\ number_field q2 /\
       subfield_generated q1 {} = q1 /\ subfield_generated q2 {} = q2 /\
       ring_isomorphism(q1,q2) h /\
       prime_ideal (ring_of_integers q1) p /\ ~(p = {ring_0(ring_of_integers
           q1)}) /\
       s IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
           q1) p))
       ==> standard_local_character q2 (IMAGE h p)
            (adic_completion_field_hom (ring_of_integers q1,ring_of_integers q2)
                h
              p (IMAGE h p) s) =
           standard_local_character q1 p s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_isomorphism(ring_of_integers q1:A ring,ring_of_integers
        q2:B ring) h`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_ISOMORPHISM_RING_OF_INTEGERS]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`ring_of_integers q1:A ring`; `ring_of_integers q2:B ring`;
        `h:A->B`]
      RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th0 -> let fw = CONJUNCT1 th0 and bw = CONJUNCT2 th0 in
    MP_TAC(SPEC `p:A->bool` fw) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers q1:A ring`; `ring_of_integers q2:B ring`;
        `h:A->B`;
                   `p:A->bool`; `IMAGE (h:A->B) p`]
                       ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1)
        THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s:(num->A->bool)#(num->A->bool)->bool` o
        CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`q1:A ring`; `p:A->bool`;
        `s:(num->A->bool)#(num->A->bool)->bool`]
      SLC343_RAT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`q2:B ring`; `IMAGE (h:A->B) p`; rand(lhs
        w)] SLC343_RAT)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[rational_adelic_character; INF344; COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN
     `!x y. x IN {P | prime_ideal (ring_of_integers q1) P /\
                      ~(P = {ring_0(ring_of_integers q1)})} /\
            y IN {P | prime_ideal (ring_of_integers q1) P /\
                      ~(P = {ring_0(ring_of_integers q1)})} /\
            IMAGE (h:A->B) x = IMAGE h y ==> x = y`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `x:A->bool` fw) THEN MP_TAC(SPEC `y:A->bool` fw) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{Q | prime_ideal (ring_of_integers q2) Q /\ ~(Q = {ring_0(ring_of_integers
         q2)})} =
      IMAGE (IMAGE (h:A->B))
       {P | prime_ideal (ring_of_integers q1) P /\ ~(P =
           {ring_0(ring_of_integers q1)})}`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Q:B->bool` THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN
        EXISTS_TAC `{a | a IN ring_carrier(ring_of_integers q1) /\ (h:A->B) a IN
            Q}` THEN
        MP_TAC(SPEC `Q:B->bool` bw) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
        MP_TAC(SPEC `P:A->bool` fw) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`IMAGE (h:A->B)`; rand(lhs w);
      `{P | prime_ideal (ring_of_integers (q1:A ring)) P /\
            ~(P = {ring_0(ring_of_integers q1)})}`] CPRODUCT_IMAGE)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `P1:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    MP_TAC(SPEC `P1:A->bool` fw) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[o_THM; RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `IMAGE (h:A->B) P1 = IMAGE h p <=> P1 = p` SUBST1_TAC THENL
     [EQ_TAC THENL [DISCH_TAC; MESON_TAC[]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC SLC344_PSC_HISO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers q1:A ring`; `ring_of_integers q2:B ring`;
        `h:A->B`;
                   `P1:A->bool`; `IMAGE (h:A->B) P1`]
                       ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1)
        THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
    MATCH_MP_TAC SLC344_PSC_HISO THEN ASM_REWRITE_TAC[RING_0])) in
  let SLC344_ELLMAP = prove
   (`!(k:A ring) (l:B ring) (h:A->B) p P.
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
           /\
       prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
       ==> IMAGE h {x | x IN ring_carrier(ring_of_integers(subfield_generated k
           {})) /\
                        x IN p} =
           {x | x IN ring_carrier(ring_of_integers(subfield_generated l {})) /\ x IN P}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[]
        THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `l:B ring`; `h:A->B`;
      `{x | x IN ring_carrier(ring_of_integers(subfield_generated (k:A ring) {})) /\ x IN p}`;
      `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IMAGE_I]) THEN ASM SET_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] SLC344_QISO) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_RING_OF_INTEGERS) THEN
    REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN SET_TAC[]) in
  (* Verbatim copy of ADIC_COMPLETION_FIELD_HOM_TOWER of                 *)
  (* FLT/ideleclass_pgroup.ml.                                            *)
  let TOWER344 = prove
   (`!(k:A ring) (l:B ring) (N:C ring) h j P W W' x.
          number_field k /\ number_field l /\ number_field N /\
          ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
          prime_ideal (ring_of_integers N) W' /\ IMAGE j W SUBSET W' /\
          x IN ring_carrier(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P))
          ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers N)
               j W W'
               (adic_completion_field_hom (ring_of_integers k,ring_of_integers
                   l)
                 h P W x) =
              adic_completion_field_hom (ring_of_integers k,ring_of_integers N)
               (j o h) P W' x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B) /\
      ring_monomorphism(ring_of_integers l,ring_of_integers N) (j:B->C)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`; `W:B->bool`; `W':C->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier(ring_of_integers k) /\
           ((j:B->C) o (h:A->B)) a IN W'} = P`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B)
                   x IN W}` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `a:A` THEN
      ASM_CASES_TAC `a IN ring_carrier(ring_of_integers(k:A ring))` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) a IN ring_carrier(ring_of_integers l)`
        ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]
           o
          CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism] o
          check (fun th -> concl th =
            `ring_monomorphism(ring_of_integers k,ring_of_integers l)
             (h:A->B)`)) THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `{x | x IN ring_carrier(ring_of_integers l) /\ (j:B->C) x IN W'} = W`
           THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `(h:A->B) a`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[adic_completion_field_hom] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `ring_of_integers(l:B ring)`;
      `ring_of_integers(N:C ring)`; `h:A->B`; `j:B->C`;
      `P:A->bool`; `W:B->bool`; `W':C->bool`;
      `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
      `fraction_ring(adic_completion_ring (ring_of_integers(l:B ring)) W)`;
      `fraction_ring(adic_completion_ring (ring_of_integers(N:C ring)) W')`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(k:A ring)) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(l:B ring)) W)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) W) a}`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(N:C ring)) W')
        {a | ring_regular (adic_completion_ring (ring_of_integers N) W') a}`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]) in
  let SLC344_PTW =
    let R0 = CONJUNCT1 RING_OF_INTEGERS in
    prove
   (`!(k:A ring) (l:B ring) (h:A->B) p P t.
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
           /\
       prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
       t IN ring_carrier(fraction_ring(adic_completion_ring
              (ring_of_integers(subfield_generated k {}))
              {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                  {})) /\
                   y IN p}))
       ==> adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h p
           P
            (adic_completion_field_hom
              (ring_of_integers(subfield_generated k {}),ring_of_integers k) I
              {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                  {})) /\
                   y IN p} p t) =
           adic_completion_field_hom
            (ring_of_integers(subfield_generated l {}),ring_of_integers
                l) I
            {y | y IN ring_carrier(ring_of_integers(subfield_generated l {})) /\ y IN P}
            P
            (adic_completion_field_hom
              (ring_of_integers(subfield_generated k {}),
               ring_of_integers(subfield_generated l {})) h
              {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                  {})) /\
                   y IN p}
              {y | y IN ring_carrier(ring_of_integers(subfield_generated l
                  {})) /\
                   y IN P} t)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[]
        THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[R0]; STRIP_TAC] THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers (l:B ring))})` ASSUME_TAC THENL
     [ASM_SMT_TAC[R0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `P:B->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[]
        THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
        SLC344_ELLMAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] SLC344_QISO) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[R0]) THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `l:B ring`;
        `I:A->A`; `h:A->B`;
      `{y | y IN ring_carrier(ring_of_integers(subfield_generated (k:A ring) {})) /\ y IN p}`;
      `p:A->bool`; `P:B->bool`; `t:(num->A->bool)#(num->A->bool)->bool`]
          TOWER344) THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `subfield_generated (l:B ring)
        {}`;
      `l:B ring`; `h:A->B`; `I:B->B`;
      `{y | y IN ring_carrier(ring_of_integers(subfield_generated (k:A ring) {})) /\ y IN p}`;
      `{y | y IN ring_carrier(ring_of_integers(subfield_generated (l:B ring) {})) /\ y IN P}`;
      `P:B->bool`; `t:(num->A->bool)#(num->A->bool)->bool`] TOWER344) THEN
    REWRITE_TAC[I_O_ID] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; SUBSET_REFL] THEN
        MESON_TAC[]) in
  let SLC344_TRL =
    let R0 = CONJUNCT1 RING_OF_INTEGERS in
    let FLD = prove
     (`!(q:C ring) P. number_field q /\ prime_ideal (ring_of_integers q) P /\
         ~(P = {ring_0 q})
         ==> field(fraction_ring(adic_completion_ring (ring_of_integers q) P))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers q:C ring`; `q:C ring`; `I:C->C`;
          `P:C->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; R0]) in
    let IMG344 = prove
     (`!(f:C->D) (g:E->D) (u:C->E) s t.
         (!x. x IN s ==> f x = g(u x)) /\ IMAGE u s = t ==> IMAGE f s = IMAGE g
             t`,
      SET_TAC[]) in
    prove
   (`!(k:A ring) (l:B ring) (h:A->B) p P x.
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
           /\
       prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
       x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
           P))
       ==> adic_completion_field_hom
            (ring_of_integers(subfield_generated k {}),
             ring_of_integers(subfield_generated l {})) h
            {y | y IN ring_carrier(ring_of_integers(subfield_generated k {})) /\ y IN p}
            {y | y IN ring_carrier(ring_of_integers(subfield_generated l {})) /\ y IN P}
            (algebra_trace (fraction_ring(adic_completion_ring
                (ring_of_integers(subfield_generated k {}))
                 {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                     {})) /\ y IN p}),
               fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (adic_completion_field_hom
                (ring_of_integers(subfield_generated k {}),ring_of_integers k) I
                {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                    {})) /\ y IN p} p)
              (algebra_trace (fraction_ring(adic_completion_ring
                  (ring_of_integers k) p),
                 fraction_ring(adic_completion_ring (ring_of_integers l) P))
                (adic_completion_field_hom (ring_of_integers k,ring_of_integers
                    l) h p P) x)) =
           algebra_trace (fraction_ring(adic_completion_ring
               (ring_of_integers(subfield_generated l {}))
               {y | y IN ring_carrier(ring_of_integers(subfield_generated l
                   {})) /\ y IN P}),
             fraction_ring(adic_completion_ring (ring_of_integers l) P))
            (adic_completion_field_hom
              (ring_of_integers(subfield_generated l {}),ring_of_integers l) I
              {y | y IN ring_carrier(ring_of_integers(subfield_generated l
                  {})) /\ y IN P} P) x`,
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[R0]) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[R0]
        THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN ASM_REWRITE_TAC[R0] THEN
          STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `P:B->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[R0]
        THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
        SLC344_ELLMAP) THEN
    ASM_REWRITE_TAC[R0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] SLC344_QISO) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
        `{y | y IN ring_carrier(ring_of_integers(subfield_generated (k:A ring) {})) /\ y IN p}`;
      `p:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[R0] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (l:B ring) {}`; `l:B ring`; `I:B->B`;
        `{y | y IN ring_carrier(ring_of_integers(subfield_generated (l:B ring) {})) /\ y IN P}`;
      `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[R0] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[R0]) THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) {})`;
      `ring_of_integers(subfield_generated (l:B ring) {})`; `h:A->B`; `{y | y
          IN ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))
              /\ y IN p}`; `{y | y IN
                  ring_carrier(ring_of_integers(subfield_generated (l:B ring) {})) /\ y IN P}`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
         RING_ISOMORPHISM_RING_OF_INTEGERS; R0];
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
          REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
        SLC344_PTW) THEN
    ASM_REWRITE_TAC[R0] THEN DISCH_TAC THEN
    W(fun (asl,w) -> let t1 = rand(lhs w) in
        let t2 = rand t1 in
       let k1,l1 = dest_pair(rand(rator(rator t1))) and m1 =
           snd(dest_pair(rand(rator(rator t2)))) in
       MP_TAC(ISPECL [rand(rator t1); rand(rator t2); k1; l1; m1; rand t2]
           ALGEBRA_TRACE_NORM_TOWER)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[field_extension; FLD]; DISCH_THEN(SUBST1_TAC o
        SYM o CONJUNCT1)] THEN
    W(fun (asl,w) -> let gf = rator(lhs w) and t1 = rand(lhs w) in
       let k1,m1 = dest_pair(rand(rator(rator t1))) in
       let k2 = fst(dest_pair(rand(rator(rator(rhs w))))) in
       MP_TAC(ISPECL [rand(rator t1); rand(rator(rhs w)); k1; k2; m1; rand t1]
         ALGEBRA_TRACE_NORM_EQ_IMAGE) THEN
       ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
          [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
           EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A
               ring)) p)` THEN
           ASM_REWRITE_TAC[];
           MATCH_MP_TAC IMG344 THEN EXISTS_TAC gf THEN ASM_REWRITE_TAC[o_THM]];
         DISCH_THEN(MP_TAC o CONJUNCT1)]) THEN
    REWRITE_TAC[o_THM] THEN
    W(fun (asl,w) ->
      let b = rand w in
      let gf = rator(lhs b) and tr1 = rand(lhs b) and tr2 = rhs b in
      let hl = rator(rhs(lhand w)) in
      let ql,lp = dest_pair(rand(rator(rator tr2))) in
      let mono = list_mk_icomb "ring_monomorphism" [mk_pair(ql,lp); hl] in
      FIRST_ASSUM(MP_TAC o SPECL [mk_comb(gf,tr1); tr2] o CONJUNCT2 o
        REWRITE_RULE[ring_monomorphism] o check (fun th -> aconv (concl th)
            mono))) THEN
    DISCH_THEN(fun inj -> DISCH_TAC THEN MATCH_MP_TAC inj) THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN CONJ_TAC THENL
     [W(fun (asl,w) -> FIRST_ASSUM(fun th -> if is_eq(concl th) && aconv
         (rhs(concl th)) (rand w)
                                            then SUBST1_TAC(SYM th) else
                                        NO_TAC)) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]]) in
  let R0 = CONJUNCT1 RING_OF_INTEGERS in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) p P x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
         /\
     prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
     x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
         P))
     ==> standard_local_character l P x =
         standard_local_character k p
          (algebra_trace
            (fraction_ring(adic_completion_ring (ring_of_integers k) p),
             fraction_ring(adic_completion_ring (ring_of_integers l) P))
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h
                p P) x)`,
  REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[R0]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN ASM_REWRITE_TAC[R0] THEN
        STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[R0]
      THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`] SLC343_ELL) THEN ASM_REWRITE_TAC[R0]
      THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`;
      `x:(num->B->bool)#(num->B->bool)->bool`]
    SLC343_PRIME) THEN
  ASM_REWRITE_TAC[R0] THEN DISCH_THEN SUBST1_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; rand(rhs w)]
      SLC343_PRIME)) THEN
  ASM_REWRITE_TAC[R0; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC
      THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                 `x:(num->B->bool)#(num->B->bool)->bool`] SLC344_TRL) THEN
  ASM_REWRITE_TAC[R0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      SLC344_ELLMAP) THEN
  ASM_REWRITE_TAC[R0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SLC344_RAT_ISO THEN
  ASM_SIMP_TAC[SLC344_QISO; NUMBER_FIELD_IMP_FIELD;
      ALGEBRA_TRACE_NORM_IN_CARRIER; R0] THEN
  SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN; SING_SUBSET; EMPTY_SUBSET;
           RING_0] THEN
  REWRITE_TAC[SUBFIELD_GENERATED]);;

(* The first five local lemmas are copies of local lemmas of                 *)
(* HIGHER_UNITS_AT_NORM_UNRAMIFIED of FLT/higher_unit_norms.ml (each local   *)
(* name X there renamed X345; that file is not loaded here); the others are  *)
(* the steps of the proof.                                                   *)

let ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_UNRAMIFIED =
  (* Verbatim copies of local lemmas of HIGHER_UNITS_AT_NORM_UNRAMIFIED. *)
  let red345 = prove
   (`!(r:A ring) (s:B ring) (h:A->B) (n:num) (w:num->B) (b:A).
          ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
          b IN ring_carrier r
          ==> ?g. ring_homomorphism
                   (quotient_ring r (ideal_generated r {b}),
                    quotient_ring s (ideal_generated s {h b})) g /\
                  (!a. a IN ring_carrier r
                       ==> g(ring_coset r (ideal_generated r {b}) a) =
                           ring_coset s (ideal_generated s {h b}) (h a)) /\
                  free_basis
                   (quotient_ring r (ideal_generated r {b}),
                    quotient_ring s (ideal_generated s {h b})) g n
                   (ring_coset s (ideal_generated s {h b}) o w) /\
                  (!x. x IN ring_carrier s
                       ==> algebra_trace
                            (quotient_ring r (ideal_generated r {b}),
                             quotient_ring s (ideal_generated s {h b})) g
                            (ring_coset s (ideal_generated s {h b}) x) =
                           ring_coset r (ideal_generated r {b})
                            (algebra_trace (r,s) h x) /\
                           algebra_norm
                            (quotient_ring r (ideal_generated r {b}),
                             quotient_ring s (ideal_generated s {h b})) g
                            (ring_coset s (ideal_generated s {h b}) x) =
                           ring_coset r (ideal_generated r {b})
                            (algebra_norm (r,s) h x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `n:num`; `w:num->B`;
      `b:A`] FREE_BASIS_QUOTIENT_RING_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `g:(A->bool)->(B->bool)` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `g:(A->bool)->(B->bool)`;
      `ring_coset r (ideal_generated r {b:A})`;
      `ring_coset s (ideal_generated s {(h:A->B) b})`;
      `r:A ring`; `s:B ring`; `quotient_ring r (ideal_generated r {b:A})`;
      `quotient_ring s (ideal_generated s {(h:A->B) b})`;
      `n:num`; `w:num->B`; `x:B`] ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED];
      DISCH_THEN ACCEPT_TAC]) in
  let setup345 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> (?b:num->num->B->bool.
              free_basis
               (adic_completion_ring (ring_of_integers k) P,
                adic_completion_ring (ring_of_integers l) W)
               (adic_completion_ring_hom (ring_of_integers l) W h)
               (residue_degree (ring_of_integers k,ring_of_integers l) h W)
               b) /\
           (!x:num->B->bool.
              x IN ring_carrier (adic_completion_ring (ring_of_integers l) W)
              ==> algebra_norm
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                    fraction_ring(adic_completion_ring (ring_of_integers l) W))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h P W)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) W)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) W) a}
                     x) =
                  ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) P) a}
                   (algebra_norm
                     (adic_completion_ring (ring_of_integers k) P,
                      adic_completion_ring (ring_of_integers l) W)
                     (adic_completion_ring_hom (ring_of_integers l) W h) x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_monomorphism (ring_of_integers (k:A ring),ring_of_integers (l:B
       ring))
        (h:A->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
        `ring_of_integers (l:B ring)`; `h:A->B`; `W:B->bool`; `P:A->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                     ARITH_RULE `1 <= (n:num) ==> ~(n = 0)`];
        ASM_REWRITE_TAC[MULT_CLAUSES] THEN
        DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool`
          (fun th -> EXISTS_TAC `b:num->num->B->bool` THEN
                     ACCEPT_TAC(CONJUNCT1 th)))];
      X_GEN_TAC `x:num->B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
        `ring_of_integers (l:B ring)`; `h:A->B`; `W:B->bool`; `P:A->bool`;
        `x:num->B->bool`] DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                     ARITH_RULE `1 <= (n:num) ==> ~(n = 0)`];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]) in
  let resfin345 = prove
   (`!(l:B ring) (W:B->bool).
       number_field l /\ prime_ideal (ring_of_integers l) W /\
       ~(W = {ring_0 l})
       ==> field
            (quotient_ring (adic_completion_ring (ring_of_integers l) W)
             (ideal_generated (adic_completion_ring (ring_of_integers l) W)
               (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W))) /\
           FINITE (ring_carrier
            (quotient_ring (adic_completion_ring (ring_of_integers l) W)
             (ideal_generated (adic_completion_ring (ring_of_integers l) W)
               (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (l:B ring)) /\
                  ~(W = {ring_0 (ring_of_integers l)})` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `W:B->bool`]
      DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_RING_FIELDNESS th;
                                     MATCH_MP ISOMORPHIC_RING_FINITENESS th])
                                       THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `maximal_ideal (ring_of_integers (l:B ring)) W`
      ASSUME_TAC THENL
       [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let unif345 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> ?q:num->A->bool.
             q IN ring_carrier (adic_completion_ring (ring_of_integers k) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers k) P) {q} =
             ideal_generated (adic_completion_ring (ring_of_integers k) P)
              (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              {adic_completion_ring_hom (ring_of_integers l) W h q} =
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W)`,
    (REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC)) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `P:A->bool`; `W:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)))))) THEN
    (MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `P:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN
      `(a:A) IN ring_carrier (ring_of_integers k)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (MATCH_MP RING_IDEAL_IMP_SUBSET
       (MATCH_MP PRIME_IMP_RING_IDEAL
         (ASSUME `prime_ideal (ring_of_integers (k:A ring)) P`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `~((a:A) = ring_0 (ring_of_integers k))`
      ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((a:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `2:num`]
        RING_IDEAL_IDEAL_POW) THEN
      SIMP_TAC[ring_ideal];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `(h:A->B) a IN W` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (h:A->B) P SUBSET W` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
      `(h:A->B) a IN ring_carrier (ring_of_integers l)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (MATCH_MP RING_IDEAL_IMP_SUBSET
       (MATCH_MP PRIME_IMP_RING_IDEAL
         (ASSUME `prime_ideal (ring_of_integers (l:B ring)) W`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
      `~((h:A->B) a = ring_0 (ring_of_integers l))` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism (ring_of_integers (k:A ring),
                     ring_of_integers (l:B ring)) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((a:A) = ring_0 (ring_of_integers k))` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
      `~((h:A->B) a IN ideal_pow (ring_of_integers l) W 2)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `W:B->bool`;
        `(h:A->B) a`; `2:num`] DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
        `ring_of_integers (l:B ring)`; `h:A->B`; `W:B->bool`; `a:A`]
        IDEAL_VALUATION_HOMOMORPHIC_IMAGE_SING) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `a:A`;
        `2:num`] DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `ring_of_integers (l:B ring)`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)) THEN
    (EXISTS_TAC
      `adic_completion_ring_map (ring_of_integers (k:A ring)) P (a:A)` THEN
    ASM_SIMP_TAC[]) THEN
    (ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_UNIFORMIZER]) THEN
    (MATCH_MP_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
      (CONJUNCT1(REWRITE_RULE[ring_homomorphism]
       (MATCH_MP RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP
        (MATCH_MP PRIME_IMP_RING_IDEAL
          (ASSUME `prime_ideal (ring_of_integers (k:A ring)) P`)))))) THEN
    ASM_REWRITE_TAC[])) in
  let loc345 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> ?(q:num->A->bool) (b:num->num->B->bool).
             q IN ring_carrier (adic_completion_ring (ring_of_integers k) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers k) P) {q} =
             ideal_generated (adic_completion_ring (ring_of_integers k) P)
              (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              {adic_completion_ring_hom (ring_of_integers l) W h q} =
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W) /\
             ring_homomorphism
              (adic_completion_ring (ring_of_integers k) P,
               adic_completion_ring (ring_of_integers l) W)
              (adic_completion_ring_hom (ring_of_integers l) W h) /\
             free_basis
              (adic_completion_ring (ring_of_integers k) P,
               adic_completion_ring (ring_of_integers l) W)
              (adic_completion_ring_hom (ring_of_integers l) W h)
              (residue_degree (ring_of_integers k,ring_of_integers l) h W) b /\
             field (quotient_ring (adic_completion_ring (ring_of_integers k) P)
               (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 {q})) /\
             field (quotient_ring (adic_completion_ring (ring_of_integers l) W)
               (ideal_generated (adic_completion_ring (ring_of_integers l) W)
                 {adic_completion_ring_hom (ring_of_integers l) W h q})) /\
             FINITE (ring_carrier
              (quotient_ring (adic_completion_ring (ring_of_integers l) W)
               (ideal_generated (adic_completion_ring (ring_of_integers l) W)
                 {adic_completion_ring_hom (ring_of_integers l) W h q})))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      MP_TAC(MATCH_MP setup345 th) THEN MP_TAC(MATCH_MP unif345 th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num->A->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:num->num->B->bool`)
      (K ALL_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
      `W:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))
       THEN
    SUBGOAL_THEN `~(W = {ring_0 (l:B ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(W = {ring_0 (ring_of_integers (l:B ring))})` THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`q:num->A->bool`; `b:num->num->B->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[resfin345] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `ring_of_integers (l:B ring)`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      SIMP_TAC[]]) in
  (* The steps of the proof. *)
  let ONEADD346 = RING_RULE
   `!(r:C ring) (x:C). x IN ring_carrier r ==>
       ring_add r (ring_1 r) (ring_sub r x (ring_1 r)) = x` in
  let MULAC346 = RING_RULE
   `!(r:C ring) (x:C) y z. x IN ring_carrier r /\ y IN ring_carrier r /\
       z IN ring_carrier r
       ==> ring_mul r (ring_mul r x y) z = ring_mul r y (ring_mul r x z)` in
  let TS345 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) (P:B->bool) (a:num->A->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
       ramification_index (ring_of_integers k,ring_of_integers l) h P = 1 /\
       a IN ring_carrier (adic_completion_ring (ring_of_integers k) p)
       ==> ?z. z IN ring_carrier (adic_completion_ring (ring_of_integers l) P)
           /\
               algebra_trace (adic_completion_ring (ring_of_integers k) p,
                              adic_completion_ring (ring_of_integers l) P)
                             (adic_completion_ring_hom (ring_of_integers l) P h)
                             z = a`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      loc345) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num->A->bool`
      (X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    REWRITE_TAC[DVR] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring))
        (p:A->bool)`; `adic_completion_ring (ring_of_integers (l:B ring))
            (P:B->bool)`; `adic_completion_ring_hom (ring_of_integers (l:B
                ring)) (P:B->bool) (h:A->B)`;
      `residue_degree (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
        (h:A->B) P`; `b:num->num->B->bool`; `q:num->A->bool`] red345) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `gq:((num->A->bool)->bool)->((num->B->bool)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "trc"))))) THEN
    MP_TAC(ISPECL [`gq:((num->A->bool)->bool)->((num->B->bool)->bool)`;
      `quotient_ring (adic_completion_ring (ring_of_integers (k:A ring))
          (p:A->bool)) (ideal_generated (adic_completion_ring (ring_of_integers
              (k:A ring)) (p:A->bool)) {q:num->A->bool})`; `quotient_ring
                  (adic_completion_ring (ring_of_integers (l:B ring))
                      (P:B->bool)) (ideal_generated (adic_completion_ring
                          (ring_of_integers (l:B ring)) (P:B->bool))
                              {(adic_completion_ring_hom (ring_of_integers (l:B
                                  ring)) (P:B->bool) (h:A->B))
                                      (q:num->A->bool)})`]
                                        ALGEBRA_TRACE_SURJECTIVE_FINITE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[field_extension] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC (`ring_1 (quotient_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) (p:A->bool)) (ideal_generated
            (adic_completion_ring (ring_of_integers (k:A ring)) (p:A->bool))
                {q:num->A->bool}))`) o MATCH_MP (SET_RULE
     `IMAGE (f:C->D) s = t ==> !y. y IN t ==> ?x. x IN s /\ f x = y`)) THEN
    ANTS_TAC THENL [REWRITE_TAC[RING_1]; ALL_TAC] THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:num->B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tz0"))) THEN
    USE_THEN "trc" (MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME (`(z0:num->B->bool)
        IN ring_carrier (adic_completion_ring (ring_of_integers (l:B ring))
            (P:B->bool))`))) THEN
    USE_THEN "tz0" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[QUOTIENT_RING_1; RING_IDEAL_IDEAL_GENERATED] THEN
    ABBREV_TAC (`u = algebra_trace (adic_completion_ring (ring_of_integers (k:A
        ring)) (p:A->bool),adic_completion_ring (ring_of_integers (l:B ring))
            (P:B->bool)) (adic_completion_ring_hom (ring_of_integers (l:B ring))
                (P:B->bool) (h:A->B))
      (z0:num->B->bool)`) THEN
    SUBGOAL_THEN (`(u:num->A->bool) IN ring_carrier (adic_completion_ring
        (ring_of_integers (k:A ring)) (p:A->bool))`)
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers
        (k:A ring)) (p:A->bool)`;
       `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring))
           (p:A->bool)) {q:num->A->bool}`;
       `u:num->A->bool`; `ring_1 (adic_completion_ring (ring_of_integers (k:A
           ring)) (p:A->bool))`] RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_1; SYM th]) THEN
    DISCH_THEN(MP_TAC) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (`ring_unit (adic_completion_ring (ring_of_integers (k:A ring))
        (p:A->bool)) (u:num->A->bool)`)
    ASSUME_TAC THENL
     [SUBGOAL_THEN (`(u:num->A->bool) = ring_add (adic_completion_ring
         (ring_of_integers (k:A ring)) (p:A->bool)) (ring_1
             (adic_completion_ring (ring_of_integers (k:A ring)) (p:A->bool)))
                 (ring_sub (adic_completion_ring (ring_of_integers (k:A ring))
                     (p:A->bool)) u (ring_1 (adic_completion_ring
                         (ring_of_integers (k:A ring)) (p:A->bool))))`)
      SUBST1_TAC THENL [ASM_SIMP_TAC[ONEADD346]; ALL_TAC] THEN
      MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
      MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring))
          (p:A->bool)`; `ideal_generated (adic_completion_ring (ring_of_integers
              (k:A ring)) (p:A->bool)) (IMAGE (adic_completion_ring_map
                  (ring_of_integers (k:A ring)) p) p)`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC (`ring_mul (adic_completion_ring (ring_of_integers (l:B ring))
        (P:B->bool)) ((adic_completion_ring_hom (ring_of_integers (l:B ring))
            (P:B->bool) (h:A->B)) (ring_mul (adic_completion_ring
                (ring_of_integers (k:A ring)) (p:A->bool)) (ring_inv
                    (adic_completion_ring (ring_of_integers (k:A ring))
                        (p:A->bool)) u) (a:num->A->bool))) (z0:num->B->bool)`)
                            THEN
    MP_TAC(ISPECL [`adic_completion_ring_hom (ring_of_integers (l:B ring))
        (P:B->bool) (h:A->B)`; `adic_completion_ring (ring_of_integers (k:A
            ring)) (p:A->bool)`; `adic_completion_ring (ring_of_integers (l:B
                ring)) (P:B->bool)`;
      `ring_mul (adic_completion_ring (ring_of_integers (k:A ring)) (p:A->bool))
          (ring_inv (adic_completion_ring (ring_of_integers (k:A ring))
              (p:A->bool)) u) (a:num->A->bool)`;
      `z0:num->B->bool`] ALGEBRA_TRACE_SCALAR) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISCH_THEN(K ALL_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC (`adic_completion_ring (ring_of_integers (k:A ring))
          (p:A->bool)`) THEN ASM_SIMP_TAC[RING_MUL; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN (`ring_mul (adic_completion_ring (ring_of_integers (k:A ring))
        (p:A->bool)) (ring_mul (adic_completion_ring (ring_of_integers (k:A
            ring)) (p:A->bool)) (ring_inv (adic_completion_ring
                (ring_of_integers (k:A ring)) (p:A->bool)) u) a) u = ring_mul
                    (adic_completion_ring (ring_of_integers (k:A ring))
                        (p:A->bool)) (a:num->A->bool)
      (ring_mul (adic_completion_ring (ring_of_integers (k:A ring)) (p:A->bool))
          (ring_inv (adic_completion_ring (ring_of_integers (k:A ring))
              (p:A->bool)) u) u)`) SUBST1_TAC THENL
     [ASM_SIMP_TAC[MULAC346; RING_INV];
      ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_RID]]) in
  let VPK346 = prove
   (`!(r:A ring) (P:A->bool).
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
       ==> dedekind_domain (adic_completion_ring r P) /\
           field_of_fractions (adic_completion_ring r P,
                               fraction_ring (adic_completion_ring r P))
            (ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a}) /\
           prime_ideal (adic_completion_ring r P)
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P)) /\
           ~(ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P) =
             {ring_0 (adic_completion_ring r P)}) /\
           IMAGE (ring_fractionate (adic_completion_ring r P)
                   {a | ring_regular (adic_completion_ring r P) a})
                 (ring_carrier (adic_completion_ring r P)) =
           {x | x IN ring_carrier (fraction_ring (adic_completion_ring r P)) /\
                (x = ring_0 (fraction_ring (adic_completion_ring r P)) \/
                 &0 <= dedekind_valuation
                        (adic_completion_ring r P,
                         fraction_ring (adic_completion_ring r P))
                        (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                        (ideal_generated (adic_completion_ring r P)
                          (IMAGE (adic_completion_ring_map r P) P)) x)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (adic_completion_ring (r:A ring) P)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[DVR_IMP_DEDEKIND]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field_of_fractions (adic_completion_ring (r:A ring) P,
                          fraction_ring (adic_completion_ring r P))
       (ring_fractionate (adic_completion_ring r P)
         {a | ring_regular (adic_completion_ring r P) a})`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING;
                   DEDEKIND_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `DVR (adic_completion_ring (r:A ring) P)` THEN
      REWRITE_TAC[DVR] THEN STRIP_TAC THEN
      UNDISCH_TAC `~field (adic_completion_ring (r:A ring) P)` THEN
      REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
        `fraction_ring (adic_completion_ring (r:A ring) P)`;
        `ring_fractionate (adic_completion_ring (r:A ring) P)
           {a | ring_regular (adic_completion_ring r P) a}`;
        `ideal_generated (adic_completion_ring (r:A ring) P)
           (IMAGE (adic_completion_ring_map r P) P)`] DVR_DEDEKIND_VALUATION)
               THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]])
          in
  let LV346 = prove
   (`!(k:A ring) (p:A->bool) (nv:((num->A->bool)#(num->A->bool)->bool)->real)
       (p0:((num->A->bool)#(num->A->bool)->bool))
           (x:((num->A->bool)#(num->A->bool)->bool)) (n:int).
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
         /\
     (!x. nv x = if x = ring_0 (fraction_ring (adic_completion_ring
         (ring_of_integers (k:A ring)) (p:A->bool))) then &0
                 else &(ideal_norm (ring_of_integers (k:A ring)) (p:A->bool))
                     zpow --((dedekind_valuation (adic_completion_ring
                         (ring_of_integers (k:A ring)) (p:A->bool),fraction_ring
                             (adic_completion_ring (ring_of_integers (k:A ring))
                                 (p:A->bool)))
    (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
    (ideal_generated (adic_completion_ring (ring_of_integers k) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))) x)) /\
     nv p0 = inv(&(ideal_norm (ring_of_integers (k:A ring)) (p:A->bool)))
     ==> (nv x <= inv(nv p0) zpow n <=>
          x = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers (k:A
              ring)) (p:A->bool))) \/ --n <= (dedekind_valuation
                  (adic_completion_ring (ring_of_integers (k:A ring))
                      (p:A->bool),fraction_ring (adic_completion_ring
                          (ring_of_integers (k:A ring)) (p:A->bool)))
    (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
    (ideal_generated (adic_completion_ring (ring_of_integers k) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))) x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (ring_of_integers (k:A
        ring))
      (p:A->bool)))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN (`&1 < (&(ideal_norm (ring_of_integers (k:A ring))
        (p:A->bool)):real)`) ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
      UNDISCH_TAC `prime_ideal (ring_of_integers (k:A ring)) p` THEN
      SIMP_TAC[prime_ideal; proper_ideal; PSUBSET] THEN
      DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (`!m n:int. (&(ideal_norm (ring_of_integers (k:A ring))
        (p:A->bool)):real) zpow m <= &(ideal_norm (ring_of_integers (k:A ring))
            (p:A->bool)) zpow n <=> m <= n`)
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN EQ_TAC THENL
       [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
        REWRITE_TAC[INT_NOT_LE; REAL_NOT_LE] THEN
        ASM_MESON_TAC[REAL_ZPOW_MONO_LT];
        ASM_MESON_TAC[REAL_ZPOW_MONO; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME (`(nv:((num->A->bool)#(num->A->bool)->bool)->real) p0 =
        inv(&(ideal_norm (ring_of_integers (k:A ring)) (p:A->bool)))`)] THEN
    REWRITE_TAC[REAL_INV_INV] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC REAL_ZPOW_LE THEN REWRITE_TAC[REAL_POS];
      MATCH_ACCEPT_TAC(INT_ARITH `!a n:int. --a <= n <=> --n <= a`)]) in
  let TV346 = prove
   (`!(R:B ring) (K:A ring) h q (m:int).
       DVR R /\ field_of_fractions (R,K) h /\ q IN ring_carrier R /\
       maximal_ideal R (ideal_generated R {q})
       ==> ?c. c IN ring_carrier K /\ ~(c = ring_0 K) /\
               dedekind_valuation (R,K) h (ideal_generated R {q}) c = m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = ring_0 (R:B ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `maximal_ideal R (ideal_generated R {ring_0 (R:B ring)})` THEN
      REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0] THEN
      UNDISCH_TAC `DVR(R:B ring)` THEN REWRITE_TAC[DVR] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_irreducible R (q:B)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `q:B`] RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `DVR(R:B ring)` THEN SIMP_TAC[DVR];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `dedekind_domain(R:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DVR_IMP_DEDEKIND]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ideal_generated R {q:B} = {ring_0 R})` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `\s:B->bool. (q:B) IN s`) THEN
      REWRITE_TAC[IN_SING] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN
     `dedekind_valuation (R,K) (h:B->A) (ideal_generated R {q}) (h q) = &1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `ideal_generated R {q:B}`; `q:B`]
        DEDEKIND_VALUATION_IMAGE) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IDEAL_VALUATION_PRIME; MAXIMAL_IMP_PRIME_IDEAL] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) q IN ring_carrier K /\ ~(h q = ring_0 K)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ~(ring_pow K ((h:B->A) q) n = ring_0 K)` ASSUME_TAC THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC) (SPEC `m:int` INT_IMAGE)
    THENL
     [EXISTS_TAC `ring_pow K ((h:B->A) q) n`;
      EXISTS_TAC `ring_inv K (ring_pow K ((h:B->A) q) n)`] THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_INV_EQ_0; DEDEKIND_VALUATION_INV;
                 DEDEKIND_VALUATION_POW; INT_MUL_RID; MAXIMAL_IMP_PRIME_IDEAL])
                     in
  let ABS346 = prove
   (`!(K:A ring) (L:B ring) (j:A->B) (Tr:B->A) (vK:A->int) (vL:B->int).
       field K /\ field L /\ ring_monomorphism(K,L) j /\
       Tr(ring_0 L) = ring_0 K /\
       (!y. y IN ring_carrier L ==> Tr y IN ring_carrier K) /\
       (!t y. t IN ring_carrier K /\ y IN ring_carrier L
              ==> Tr(ring_mul L (j t) y) = ring_mul K t (Tr y)) /\
       (!x y. x IN ring_carrier K /\ ~(x = ring_0 K) /\
              y IN ring_carrier K /\ ~(y = ring_0 K)
              ==> vK(ring_mul K x y) = vK x + vK y) /\
       (!x y. x IN ring_carrier L /\ ~(x = ring_0 L) /\
              y IN ring_carrier L /\ ~(y = ring_0 L)
              ==> vL(ring_mul L x y) = vL x + vL y) /\
       (!a. a IN ring_carrier K /\ ~(a = ring_0 K) ==> vL(j a) = vK a) /\
       (!y. y IN ring_carrier L /\ (y = ring_0 L \/ &0 <= vL y)
            ==> Tr y = ring_0 K \/ &0 <= vK(Tr y)) /\
       (!x. x IN ring_carrier K /\ (x = ring_0 K \/ &0 <= vK x)
            ==> ?y. y IN ring_carrier L /\ (y = ring_0 L \/ &0 <= vL y) /\
                    Tr y = x) /\
       (!n. ?t. t IN ring_carrier K /\ ~(t = ring_0 K) /\ vK t = n)
       ==> !n. (!y. y IN ring_carrier L /\ (y = ring_0 L \/ --n <= vL y)
                    ==> Tr y = ring_0 K \/ --n <= vK(Tr y)) /\
               (!x. x IN ring_carrier K /\ (x = ring_0 K \/ --n <= vK x)
                    ==> ?y. y IN ring_carrier L /\
                            (y = ring_0 L \/ --n <= vL y) /\ Tr y = x)`,
    INTRO_TAC "!K L j Tr vK vL; fK fL hj T0 Tc Ts mK mL vj iL iK tn" THEN
    X_GEN_TAC `n:int` THEN
    USE_THEN "tn" (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o SPEC `n:int`) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(j:A->B) t IN ring_carrier L /\ ~(j t = ring_0 L)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN ASM_CASES_TAC `y = ring_0 (L:B ring)` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(Tr:B->A) y = ring_0 K` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "iL" (MP_TAC o SPEC `ring_mul L ((j:A->B) t) y`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL] THEN DISJ2_TAC THEN
        USE_THEN "mL" (fun th -> ASM_SIMP_TAC[th]) THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `x = ring_0 (K:A ring)` THEN
    ASM_REWRITE_TAC[] THENL
     [STRIP_TAC THEN EXISTS_TAC `ring_0 (L:B ring)` THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    STRIP_TAC THEN
    USE_THEN "iK" (MP_TAC o SPEC `ring_mul K (t:A) x`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL] THEN DISJ2_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "zi") ASSUME_TAC))) THEN
    SUBGOAL_THEN `ring_inv K (t:A) IN ring_carrier K /\
                  ~(ring_inv K t = ring_0 K)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:A->B)(ring_inv K t) IN ring_carrier L /\
                  ~(j(ring_inv K t) = ring_0 L)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul K (ring_inv K t) (ring_mul K t x) = (x:A)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(vK:A->int)(ring_inv K t) = --n` ASSUME_TAC THENL
     [USE_THEN "mK" (MP_TAC o SPECL [`ring_inv K t:A`; `ring_mul K t x:A`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      USE_THEN "mK" (MP_TAC o SPECL [`t:A`; `x:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul L ((j:A->B)(ring_inv K t)) z` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_CASES_TAC `z = ring_0 (L:B ring)` THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        DISJ2_TAC THEN USE_THEN "mL" (fun th -> ASM_SIMP_TAC[th]) THEN
        REMOVE_THEN "zi" MP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      ASM_SIMP_TAC[]]) in
  let BALL346 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) (P:B->bool). number_field (k:A
       ring) /\ number_field (l:B ring) /\ ring_homomorphism (k,l) (h:A->B) /\
    prime_ideal (ring_of_integers k) (p:A->bool) /\ ~(p = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) (P:B->bool) /\ IMAGE h p SUBSET P /\
    ramification_index (ring_of_integers k,ring_of_integers l) h P = 1
    ==> !n:int. (!y. y IN ring_carrier (fraction_ring (adic_completion_ring
        (ring_of_integers (l:B ring)) (P:B->bool))) /\ (y = ring_0
            (fraction_ring (adic_completion_ring (ring_of_integers (l:B ring))
                (P:B->bool))) \/ --n <= (dedekind_valuation
                    (adic_completion_ring (ring_of_integers (l:B ring))
                        (P:B->bool),fraction_ring (adic_completion_ring
                            (ring_of_integers (l:B ring)) (P:B->bool)))
                                (ring_fractionate (adic_completion_ring
                                    (ring_of_integers (l:B ring)) (P:B->bool))
                                        {a | ring_regular (adic_completion_ring
                                        (ring_of_integers (l:B ring))
                                        (P:B->bool)) a}) (ideal_generated
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (l:B ring)) P) P))) y)
                 ==> (algebra_trace (fraction_ring (adic_completion_ring
                     (ring_of_integers (k:A ring)) (p:A->bool)),fraction_ring
                         (adic_completion_ring (ring_of_integers (l:B ring))
                             (P:B->bool))) (adic_completion_field_hom
                                 (ring_of_integers (k:A ring),ring_of_integers
                                     (l:B ring)) (h:A->B) p P)) y = ring_0
                                        (fraction_ring (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool))) \/ --n <=
                                        (dedekind_valuation
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool),fraction_ring
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)))
                                        (ring_fractionate (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)) {a | ring_regular
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)) a})
                                        (ideal_generated (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (k:A ring)) p) p)))
                                        ((algebra_trace (fraction_ring
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)),fraction_ring
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)))
                                        (adic_completion_field_hom
                                        (ring_of_integers (k:A
                                        ring),ring_of_integers (l:B ring))
                                        (h:A->B) p P)) y)) /\
            (!x. x IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers (k:A ring)) (p:A->bool))) /\ (x = ring_0
                    (fraction_ring (adic_completion_ring (ring_of_integers (k:A
                        ring)) (p:A->bool))) \/ --n <= (dedekind_valuation
                            (adic_completion_ring (ring_of_integers (k:A ring))
                                (p:A->bool),fraction_ring (adic_completion_ring
                                    (ring_of_integers (k:A ring)) (p:A->bool)))
                                        (ring_fractionate (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)) {a | ring_regular
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)) a})
                                        (ideal_generated (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (k:A ring)) p) p))) x)
                 ==> ?y. y IN ring_carrier (fraction_ring (adic_completion_ring
                     (ring_of_integers (l:B ring)) (P:B->bool))) /\
                         (y = ring_0 (fraction_ring (adic_completion_ring
                             (ring_of_integers (l:B ring)) (P:B->bool))) \/ --n
                                 <= (dedekind_valuation (adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                        (P:B->bool),fraction_ring
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)))
                                        (ring_fractionate (adic_completion_ring
                                        (ring_of_integers (l:B ring))
                                        (P:B->bool)) {a | ring_regular
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)) a})
                                        (ideal_generated (adic_completion_ring
                                        (ring_of_integers (l:B ring))
                                        (P:B->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (l:B ring)) P) P))) y)
                                        /\ (algebra_trace (fraction_ring
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)),fraction_ring
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)))
                                        (adic_completion_field_hom
                                        (ring_of_integers (k:A
                                        ring),ring_of_integers (l:B ring))
                                        (h:A->B) p P)) y = x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_monomorphism (ring_of_integers (k:A ring),ring_of_integers (l:B
         ring))
        (h:A->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `dedekind_domain (ring_of_integers (k:A ring)) /\
      dedekind_domain (ring_of_integers (l:B ring)) /\
      ~(p = {ring_0 (ring_of_integers k)}) /\
      ~(P = {ring_0 (ring_of_integers l)})` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`] VPK346) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `P:B->bool`] VPK346) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      loc345) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num->A->bool`
      (X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC ABS346 THEN EXISTS_TAC (`adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B) p P`)
            THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FRACTION_FIELD; DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ASM_SIMP_TAC[FRACTION_FIELD; DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ALGEBRA_TRACE_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_TRACE_SCALAR THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (l:B
          ring)`;
        `h:A->B`; `P:B->bool`; `p:A->bool`;
            `a:(num->A->bool)#(num->A->bool)->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
      ASM_REWRITE_TAC[INT_MUL_LID];
      X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN (`(y:(num->B->bool)#(num->B->bool)->bool) IN IMAGE
          (ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring))
              (P:B->bool)) {a | ring_regular (adic_completion_ring
                  (ring_of_integers (l:B ring)) (P:B->bool)) a}) (ring_carrier
                      (adic_completion_ring (ring_of_integers (l:B ring))
                          (P:B->bool)))`)
      MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:num->B->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (l:B
          ring)`;
        `h:A->B`; `P:B->bool`; `p:A->bool`; `s:num->B->bool`]
        DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `1 <= (n:num) ==> ~(n = 0)`];
        DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      SUBGOAL_THEN (`(ring_fractionate (adic_completion_ring (ring_of_integers
          (k:A ring)) (p:A->bool)) {a | ring_regular (adic_completion_ring
              (ring_of_integers (k:A ring)) (p:A->bool)) a}) (algebra_trace
                  (adic_completion_ring (ring_of_integers (k:A ring))
                      (p:A->bool),adic_completion_ring (ring_of_integers (l:B
                          ring)) (P:B->bool)) (adic_completion_ring_hom
                              (ring_of_integers (l:B ring)) (P:B->bool)
                                  (h:A->B)) (s:num->B->bool)) IN IMAGE
                                      (ring_fractionate (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)) {a | ring_regular
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)) a})
                                        (ring_carrier (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)))`)
      MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN
           REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[]];
      X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN (`(x:(num->A->bool)#(num->A->bool)->bool) IN IMAGE
          (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
              (p:A->bool)) {a | ring_regular (adic_completion_ring
                  (ring_of_integers (k:A ring)) (p:A->bool)) a}) (ring_carrier
                      (adic_completion_ring (ring_of_integers (k:A ring))
                          (p:A->bool)))`)
      MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
        `a:num->A->bool`] TS345) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:num->B->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      EXISTS_TAC (`(ring_fractionate (adic_completion_ring (ring_of_integers
          (l:B ring)) (P:B->bool)) {a | ring_regular (adic_completion_ring
              (ring_of_integers (l:B ring)) (P:B->bool)) a}) (z:num->B->bool)`)
                  THEN
      SUBGOAL_THEN (`(ring_fractionate (adic_completion_ring (ring_of_integers
          (l:B ring)) (P:B->bool)) {a | ring_regular (adic_completion_ring
              (ring_of_integers (l:B ring)) (P:B->bool)) a}) (z:num->B->bool) IN
                  IMAGE (ring_fractionate (adic_completion_ring
                      (ring_of_integers (l:B ring)) (P:B->bool)) {a |
                          ring_regular (adic_completion_ring (ring_of_integers
                              (l:B ring)) (P:B->bool)) a}) (ring_carrier
                                  (adic_completion_ring (ring_of_integers (l:B
                                      ring)) (P:B->bool)))`)
      MP_TAC THENL [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC]
          THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])
          THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (l:B
          ring)`;
        `h:A->B`; `P:B->bool`; `p:A->bool`; `z:num->B->bool`]
        DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `1 <= (n:num) ==> ~(n = 0)`]; SIMP_TAC[]];
      X_GEN_TAC `n:int` THEN
      MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring))
          (p:A->bool)`; `fraction_ring (adic_completion_ring (ring_of_integers
              (k:A ring)) (p:A->bool))`; `ring_fractionate (adic_completion_ring
                  (ring_of_integers (k:A ring)) (p:A->bool)) {a | ring_regular
                      (adic_completion_ring (ring_of_integers (k:A ring))
                          (p:A->bool)) a}`; `q:num->A->bool`; `n:int`]
        TV346) THEN
      ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) (P:B->bool)
     (nv:((num->A->bool)#(num->A->bool)->bool)->real)
         (p0:((num->A->bool)#(num->A->bool)->bool))
             (nw:((num->B->bool)#(num->B->bool)->bool)->real)
                 (P0:((num->B->bool)#(num->B->bool)->bool)).
     number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
         (k,l) (h:A->B) /\
    prime_ideal (ring_of_integers k) (p:A->bool) /\ ~(p = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) (P:B->bool) /\ IMAGE h p SUBSET P /\
    ramification_index (ring_of_integers k,ring_of_integers l) h P = 1 /\
     (!x. nv x = if x = ring_0 (fraction_ring (adic_completion_ring
         (ring_of_integers (k:A ring)) (p:A->bool))) then &0
                 else &(ideal_norm (ring_of_integers (k:A ring)) (p:A->bool))
                     zpow --((dedekind_valuation (adic_completion_ring
                         (ring_of_integers (k:A ring)) (p:A->bool),fraction_ring
                             (adic_completion_ring (ring_of_integers (k:A ring))
                                 (p:A->bool))) (ring_fractionate
                                     (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)) {a |
                                        ring_regular (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)) a}) (ideal_generated
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (k:A ring)) p) p)))
                                        x)) /\
     p0 IN ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
         (k:A ring)) (p:A->bool))) /\ nv p0 = inv(&(ideal_norm (ring_of_integers
             (k:A ring)) (p:A->bool))) /\
     (!y. nw y = if y = ring_0 (fraction_ring (adic_completion_ring
         (ring_of_integers (l:B ring)) (P:B->bool))) then &0
                 else &(ideal_norm (ring_of_integers (l:B ring)) (P:B->bool))
                     zpow --((dedekind_valuation (adic_completion_ring
                         (ring_of_integers (l:B ring)) (P:B->bool),fraction_ring
                             (adic_completion_ring (ring_of_integers (l:B ring))
                                 (P:B->bool))) (ring_fractionate
                                     (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)) {a |
                                        ring_regular (adic_completion_ring
                                        (ring_of_integers (l:B ring))
                                        (P:B->bool)) a}) (ideal_generated
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (l:B ring)) P) P)))
                                        y)) /\
     P0 IN ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
         (l:B ring)) (P:B->bool))) /\ nw P0 = inv(&(ideal_norm (ring_of_integers
             (l:B ring)) (P:B->bool)))
     ==> additive_character_level (fraction_ring (adic_completion_ring
         (ring_of_integers (l:B ring)) (P:B->bool)),nw,P0)
             (standard_local_character (l:B ring) (P:B->bool)) =
         additive_character_level (fraction_ring (adic_completion_ring
             (ring_of_integers (k:A ring)) (p:A->bool)),nv,p0)
                 (standard_local_character (k:A ring) (p:A->bool))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0 (l:B ring)}) /\
                  ~(p = {ring_0 (ring_of_integers (k:A ring))})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
          `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        ASM_SIMP_TAC[RING_OF_INTEGERS]];
      ALL_TAC] THEN
    SUBGOAL_THEN (`!(x:((num->A->bool)#(num->A->bool)->bool)) (m:int). nv x <=
        inv(nv (p0:((num->A->bool)#(num->A->bool)->bool))) zpow m <=>
       x = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers (k:A
           ring)) (p:A->bool))) \/ --m <= (dedekind_valuation
               (adic_completion_ring (ring_of_integers (k:A ring))
                   (p:A->bool),fraction_ring (adic_completion_ring
                       (ring_of_integers (k:A ring)) (p:A->bool)))
                           (ring_fractionate (adic_completion_ring
                               (ring_of_integers (k:A ring)) (p:A->bool)) {a |
                                   ring_regular (adic_completion_ring
                                       (ring_of_integers (k:A ring))
                                        (p:A->bool)) a}) (ideal_generated
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (k:A ring)) p) p)))
                                        x`) (LABEL_TAC "lvk") THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC LV346 THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    SUBGOAL_THEN (`!(y:((num->B->bool)#(num->B->bool)->bool)) (m:int). nw y <=
        inv(nw (P0:((num->B->bool)#(num->B->bool)->bool))) zpow m <=>
       y = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers (l:B
           ring)) (P:B->bool))) \/ --m <= (dedekind_valuation
               (adic_completion_ring (ring_of_integers (l:B ring))
                   (P:B->bool),fraction_ring (adic_completion_ring
                       (ring_of_integers (l:B ring)) (P:B->bool)))
                           (ring_fractionate (adic_completion_ring
                               (ring_of_integers (l:B ring)) (P:B->bool)) {a |
                                   ring_regular (adic_completion_ring
                                       (ring_of_integers (l:B ring))
                                        (P:B->bool)) a}) (ideal_generated
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (l:B ring)) P) P)))
                                        y`) (LABEL_TAC "lvl") THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC LV346 THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    SUBGOAL_THEN (`!(y:((num->B->bool)#(num->B->bool)->bool)). y IN ring_carrier
        (fraction_ring (adic_completion_ring (ring_of_integers (l:B ring))
            (P:B->bool))) ==>
       standard_local_character (l:B ring) (P:B->bool) y =
           standard_local_character (k:A ring) (p:A->bool) ((algebra_trace
               (fraction_ring (adic_completion_ring (ring_of_integers (k:A
                   ring)) (p:A->bool)),fraction_ring (adic_completion_ring
                       (ring_of_integers (l:B ring)) (P:B->bool)))
                           (adic_completion_field_hom (ring_of_integers (k:A
                               ring),ring_of_integers (l:B ring)) (h:A->B) p P))
                                   y)`) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_TRACE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (`!n:int. (!(y:((num->B->bool)#(num->B->bool)->bool)). y IN
        ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers (l:B
            ring)) (P:B->bool))) /\
         (y = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers (l:B
             ring)) (P:B->bool))) \/ --n <= (dedekind_valuation
                 (adic_completion_ring (ring_of_integers (l:B ring))
                     (P:B->bool),fraction_ring (adic_completion_ring
                         (ring_of_integers (l:B ring)) (P:B->bool)))
                             (ring_fractionate (adic_completion_ring
                                 (ring_of_integers (l:B ring)) (P:B->bool)) {a |
                                     ring_regular (adic_completion_ring
                                        (ring_of_integers (l:B ring))
                                        (P:B->bool)) a}) (ideal_generated
                                        (adic_completion_ring (ring_of_integers
                                        (l:B ring)) (P:B->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (l:B ring)) P) P))) y)
                                        ==> standard_local_character (l:B ring)
                                        (P:B->bool) y = Cx(&1)) <=>
       (!(x:((num->A->bool)#(num->A->bool)->bool)). x IN ring_carrier
           (fraction_ring (adic_completion_ring (ring_of_integers (k:A ring))
               (p:A->bool))) /\
         (x = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers (k:A
             ring)) (p:A->bool))) \/ --n <= (dedekind_valuation
                 (adic_completion_ring (ring_of_integers (k:A ring))
                     (p:A->bool),fraction_ring (adic_completion_ring
                         (ring_of_integers (k:A ring)) (p:A->bool)))
                             (ring_fractionate (adic_completion_ring
                                 (ring_of_integers (k:A ring)) (p:A->bool)) {a |
                                     ring_regular (adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (p:A->bool)) a}) (ideal_generated
                                        (adic_completion_ring (ring_of_integers
                                        (k:A ring)) (p:A->bool)) (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers (k:A ring)) p) p))) x)
                                        ==> standard_local_character (k:A ring)
                                        (p:A->bool) x = Cx(&1))`)
    (LABEL_TAC "key") THENL
     [X_GEN_TAC `n:int` THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
        BALL346) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `n:int`) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THEN
      EQ_TAC THENL
       [DISCH_THEN(LABEL_TAC "BL") THEN
        X_GEN_TAC (`x:((num->A->bool)#(num->A->bool)->bool)`) THEN DISCH_TAC
            THEN
        USE_THEN "b2" (MP_TAC o SPEC
            (`x:((num->A->bool)#(num->A->bool)->bool)`)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN (`y:((num->B->bool)#(num->B->bool)->bool)`)
            (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
        SUBGOAL_THEN (`standard_local_character (k:A ring) (p:A->bool)
            ((algebra_trace (fraction_ring (adic_completion_ring
                (ring_of_integers (k:A ring)) (p:A->bool)),fraction_ring
                    (adic_completion_ring (ring_of_integers (l:B ring))
                        (P:B->bool))) (adic_completion_field_hom
                            (ring_of_integers (k:A ring),ring_of_integers (l:B
                                ring)) (h:A->B) p P))
                                    (y:((num->B->bool)#(num->B->bool)->bool))) =
                                        standard_local_character (l:B ring)
                                        (P:B->bool) y`)
        SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "BL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(LABEL_TAC "BK") THEN
        X_GEN_TAC (`y:((num->B->bool)#(num->B->bool)->bool)`) THEN DISCH_TAC
            THEN
        SUBGOAL_THEN (`standard_local_character (l:B ring) (P:B->bool)
            (y:((num->B->bool)#(num->B->bool)->bool)) = standard_local_character
                (k:A ring) (p:A->bool) ((algebra_trace (fraction_ring
                    (adic_completion_ring (ring_of_integers (k:A ring))
                        (p:A->bool)),fraction_ring (adic_completion_ring
                            (ring_of_integers (l:B ring)) (P:B->bool)))
                                (adic_completion_field_hom (ring_of_integers
                                    (k:A ring),ring_of_integers (l:B ring))
                                        (h:A->B) p P)) y)`)
        SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "BK" MATCH_MP_TAC THEN
        REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
        USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[additive_character_level] THEN
    USE_THEN "lvk" (fun t1 -> USE_THEN "lvl" (fun t2 -> REWRITE_TAC[t1; t2]))
        THEN
    USE_THEN "key" (fun th -> REWRITE_TAC[th]));;
