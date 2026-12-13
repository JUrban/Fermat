(* ========================================================================= *)
(* Representations of the Galois group of Q that are unramified outside a    *)
(* set of primes, and Taylor-Wiles sets of primes.                           *)
(*                                                                           *)
(* For a set S of primes of the ring of integers of Q let K_S be the         *)
(* compositum of the finite extensions of Q inside an algebraic closure qb   *)
(* that are unramified outside S (maximal_unramified_outside) and G_S its    *)
(* Galois group over Q, as in FLT/qbarunram.ml, which this file loads        *)
(* (it has the restriction from G_S' to G_S for S inside S').                *)
(*                                                                           *)
(*  GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS                                    *)
(*      a homomorphism r of the Galois group of qb over Q into a group, of   *)
(*      finite level and unramified at every prime outside S, takes the same *)
(*      value at two automorphisms that agree on K_S                         *)
(*  GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS_THROUGH                            *)
(*      such an r agrees on the Galois group with a map r' that depends on   *)
(*      the restriction of an automorphism to K_S only                       *)
(*  QBAR_UNRAMIFIED_OUTSIDE_ABSOLUTELY_IRREDUCIBLE                           *)
(*      a representation into GL_n(k) that depends on the restriction to K_S *)
(*      only, is a module of G_S and is absolutely irreducible for the       *)
(*      Galois group of qb over Q is absolutely irreducible as a module of   *)
(*      G_S                                                                  *)
(*  tw_set qb k r S p n Q                                                    *)
(*      Q is a finite set of primes q = 1 mod p^n with (q) not in S at which *)
(*      r is unramified and the image of every Frobenius element has two     *)
(*      distinct eigenvalues in k                                            *)
(*                                                                           *)
(* The definition and the theorems are those of FLT/twtower.ml, with         *)
(* the same names, statements and proofs, where they stand among the         *)
(* deformation rings of a tower of levels; here they need the files on the   *)
(* extensions unramified outside a set of primes only.                       *)
(* ========================================================================= *)

let qbarunram_reps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/matrixdeformations.ml";;
type_invention_error := false;;
needs "FLT/infgalois.ml";;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := false;;
needs "FLT/maxunramified.ml";;
type_invention_error := false;;
needs "FLT/twprimesq.ml";;
type_invention_error := false;;
needs "FLT/qbarunram.ml";;
type_invention_error := qbarunram_reps_saved_tie;;

let qbarunram_reps_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of finite level that is unramified outside S factors       *)
(* through G_S: its kernel is open and normal, the fixed field of the kernel *)
(* is a finite Galois extension of Q in which the inertia groups at the      *)
(* primes outside S are trivial, so it lies in K_S.                          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS = prove
 (`!(qb:A ring) (S:(A->bool)->bool) (V:num->A->bool) (M:num->A->bool)
    (H:X group) (r:(A->A)->X).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        (!q. prime q ==> valuation_lies_over qb (V q,M q) q) /\
        group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,H) r /\
        galois_rep_finite_level (subfield_generated qb {},qb) I H r /\
        (!q. prime q /\
             ~(ideal_generated
                (ring_of_integers(subfield_generated qb {}))
                {ring_of_num qb q} IN S)
             ==> galois_rep_unramified_at
                   (subfield_generated qb {},qb) I H r q)
        ==> !g h. g IN group_carrier
                         (galois_group(subfield_generated qb
                                         {},qb) I) /\
                  h IN group_carrier
                         (galois_group(subfield_generated qb
                                         {},qb) I) /\
                  (\x. if x IN maximal_unramified_outside
                                (subfield_generated qb {},qb) I S
                       then g x else x) =
                  (\x. if x IN maximal_unramified_outside
                                (subfield_generated qb {},qb) I S
                       then h x else x)
                  ==> r g = r h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  ABBREV_TAC
   `N = group_kernel(galois_group(subfield_generated (qb:A ring) {},
                                  qb) I,(H:X group)) (r:(A->A)->X)` THEN
  SUBGOAL_THEN
   `(N:(A->A)->bool) subgroup_of
      galois_group(subfield_generated (qb:A ring) {},qb) I /\
    N normal_subgroup_of
      galois_group(subfield_generated (qb:A ring) {},qb) I /\
    open_in (krull_topology(subfield_generated qb {},qb) I) N`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                     `qb:A ring`; `H:X group`; `r:(A->A)->X`]
        GALOIS_REP_FINITE_LEVEL_OPEN) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `closed_in (krull_topology(subfield_generated (qb:A ring) {},qb) I)
      (N:(A->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb)
                 I` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`] INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `N:(A->A)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "galE"))) THEN
  ABBREV_TAC `E = fixed_field (qb:A ring) (N:(A->A)->bool)` THEN
  SUBGOAL_THEN
   `(E:A->bool) IN
    finite_galois_subfields(subfield_generated qb {},qb) I`
  (LABEL_TAC "Efg") THENL
   [ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                     `qb:A ring`; `E:A->bool`]
        OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "galE" (fun th -> ASM_REWRITE_TAC[th]);
      EXPAND_TAC "E" THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                     `qb:A ring`; `N:(A->A)->bool`]
        INFINITE_GALOIS_CORRESPONDENCE_NORMAL_KRULL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `unramified_outside (subfield_generated qb {},qb) I
      (S:(A->bool)->bool) (E:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`; `E:A->bool`]
      UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[CONJUNCT1(CONJUNCT2
      SUBFIELD_GENERATED)] o check (fun th -> is_neg(concl th) &&
        can (find_term ((=) "ring_0" o name_of)) (concl th))) THEN
    MP_TAC(ISPECL [`qb:A ring`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    MATCH_MP_TAC QBAR_SUBFIELD_UNRAMIFIED_OF_INERTIA THEN
    MAP_EVERY EXISTS_TAC [`(V:num->A->bool) q`; `(M:num->A->bool) q`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) "valuation_lies_over" o name_of)) (concl th) &&
        not(can (find_term ((=) "galois_rep_unramified_at" o name_of))
              (concl th)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:A) IN E` THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && is_var(rhs(concl th)) &&
        name_of(rhs(concl th)) = "N" &&
        can (find_term ((=) "group_kernel" o name_of)) (lhs(concl th))
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `(g:A->A) IN
        group_carrier(inertia_group(subfield_generated qb {},qb) I
                       (subring_generated qb ((V:num->A->bool) q))
                       ((M:num->A->bool) q))` THEN
      REWRITE_TAC[inertia_group] THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},
                                   qb) I`;
                     `{f | f IN
                        group_carrier(galois_group(subfield_generated qb
                                                    {},qb) I) /\
                       IMAGE f ((M:num->A->bool) q) = M q /\ !x. x IN
                        ring_carrier(subring_generated qb
                                      ((V:num->A->bool) q)) ==> ring_sub qb
                        (f x) x IN M q}`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) "galois_rep_unramified_at" o name_of))
          (concl th))) THEN
      ASM_REWRITE_TAC[galois_rep_unramified_at] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`(V:num->A->bool) q`; `(M:num->A->bool) q`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) "valuation_lies_over" o name_of)) (concl th) &&
        not(can (find_term ((=) "galois_rep_unramified_at" o name_of))
              (concl th)))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(E:A->bool) SUBSET
    maximal_unramified_outside (subfield_generated qb {},qb) I
      (S:(A->bool)->bool)`
  (LABEL_TAC "EKS") THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`; `E:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "Efg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `h:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated (qb:A ring) {},qb) I)
      (group_inv (galois_group(subfield_generated qb {},qb) I) h) g
    IN (N:(A->A)->bool)`
  MP_TAC THENL
   [USE_THEN "galE" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_mul (galois_group(subfield_generated (qb:A ring) {},qb) I)
        (group_inv (galois_group(subfield_generated qb {},qb) I) h) g
      IN group_carrier(galois_group(subfield_generated qb {},qb) I)`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th ->
                 REWRITE_TAC[MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th])
                   o
      check (fun th -> is_comb(concl th) && can
             (find_term ((=) "subfield_of" o name_of)) (concl th) &&
                       can (find_term (fun t -> try name_of t = "E"
                                                with _ -> false))
                                                  (concl th))) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `x IN maximal_unramified_outside (subfield_generated qb {},qb) I
        (S:(A->bool)->bool)` ASSUME_TAC THENL
     [USE_THEN "EKS" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A` o check (fun th ->
      is_eq(concl th) && is_abs(lhs(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:A->A) IN group_carrier(galois_group(subfield_generated (qb:A ring)
                                              {},qb) I)`
    MP_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(fun th -> if can (find_term ((=) "permutes" o name_of))
                                 (concl th) &&
                             can (find_term ((=) `h:A->A`)) (concl th)
                          then REWRITE_TAC[MATCH_MP PERMUTES_INVERSE_EQ th]
                          else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && is_var(rhs(concl th)) &&
        name_of(rhs(concl th)) = "N" &&
        can (find_term ((=) "group_kernel" o name_of)) (lhs(concl th))
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"
      with _ -> false)) THEN
  SUBGOAL_THEN `(r:(A->A)->X) h IN group_carrier H` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      check (fun th ->
        (try fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET"
         with _ -> false) &&
        can (find_term ((=) "IMAGE" o name_of)) (concl th) &&
        can (find_term ((=) `r:(A->A)->X`)) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g = group_mul
      (galois_group(subfield_generated (qb:A ring) {},qb) I)
          h (group_mul (galois_group(subfield_generated qb {},qb) I)
               (group_inv (galois_group(subfield_generated qb {},qb) I)
                  h) g)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The same with a map r' defined on all functions: r' g is r at an          *)
(* automorphism that agrees on K_S with g where there is one.                *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS_THROUGH = prove
 (`!(qb:A ring) (S:(A->bool)->bool) (V:num->A->bool) (M:num->A->bool)
    (H:X group) (r:(A->A)->X).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        (!q. prime q ==> valuation_lies_over qb (V q,M q) q) /\
        group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,H) r /\
        galois_rep_finite_level (subfield_generated qb {},qb) I H r /\
        (!q. prime q /\
             ~(ideal_generated
                (ring_of_integers(subfield_generated qb {}))
                {ring_of_num qb q} IN S)
             ==> galois_rep_unramified_at
                   (subfield_generated qb {},qb) I H r q)
        ==> ?r'. (!g. g IN group_carrier
                             (galois_group(subfield_generated qb {},
                                           qb) I)
                      ==> r' g = r g) /\
                 (!g. r' g =
                      r' (\x. if x IN maximal_unramified_outside
                                       (subfield_generated qb {},qb)
                                       I S
                              then g x else x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS) THEN
  ABBREV_TAC
   `rs = \g:A->A. (\x. if x IN maximal_unramified_outside
                               (subfield_generated (qb:A ring) {},qb)
                               I (S:(A->bool)->bool)
                       then g x else x)` THEN
  SUBGOAL_THEN `!g:A->A. (rs:(A->A)->A->A) (rs g) = rs g` ASSUME_TAC THENL
   [EXPAND_TAC "rs" THEN REWRITE_TAC[FUN_EQ_THM] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\g:A->A. (r:(A->A)->X)
               (@h. h IN group_carrier
                          (galois_group(subfield_generated (qb:A ring)
                                         {},qb) I) /\
                    (rs:(A->A)->A->A) h = rs g)` THEN
  SUBGOAL_THEN
   `!g:A->A. (\x. if x IN maximal_unramified_outside
                           (subfield_generated (qb:A ring) {},qb) I
                           (S:(A->bool)->bool)
                  then g x else x) = rs g`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "rs" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(@h. h IN group_carrier
              (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
         (rs:(A->A)->A->A) h = rs g) IN
    group_carrier(galois_group(subfield_generated qb {},qb) I) /\
    rs(@h. h IN group_carrier
              (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
           (rs:(A->A)->A->A) h = rs g) = rs g`
  STRIP_ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "rs" THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    (try name_of(rator(lhs(concl th))) = "rs" with _ -> false))) THEN
  EXPAND_TAC "rs" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Absolute irreducibility passes from the Galois group of qb over Q to      *)
(* G_S: the restriction of an automorphism to K_S lies in G_S and acts by    *)
(* the same matrix, so the image of G_S contains that of the Galois group.   *)
(* ------------------------------------------------------------------------- *)

let QBAR_UNRAMIFIED_OUTSIDE_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^N^N) (S:(A->bool)->bool).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        field k /\
        galois_rep_absolutely_irreducible
          (subfield_generated qb {},qb) I k r /\
        (!g. r g = r (\x. if x IN maximal_unramified_outside
                                (subfield_generated qb {},qb) I S
                          then g x else x)) /\
        group_module k
          (galois_group (subfield_generated qb {},
                        subfield_generated qb
                         (maximal_unramified_outside
                           (subfield_generated qb {},qb) I S)) I)
          (free_module k {i | i < dimindex(:N)}) (matrix_action k r)
        ==> absolutely_irreducible_group_module k
              (galois_group (subfield_generated qb {},
                            subfield_generated qb
                             (maximal_unramified_outside
                               (subfield_generated qb {},qb) I S)) I)
              (free_module k {i | i < dimindex(:N)}) (matrix_action k r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `galois_group (subfield_generated qb {},qb) (I:A->A)`;
    `galois_group (subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I
                     S)) (I:A->A)`;
    `free_module (k:K ring) {i | i < dimindex(:N)}`;
    `matrix_action k (r:(A->A)->K^N^N)`; `matrix_action k (r:(A->A)->K^N^N)`]
   ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_IMAGE_SUPERSET) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(fun th -> if can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "galois_rep_absolutely_irreducible")) (concl th)
    then ASSUME_TAC(REWRITE_RULE[galois_rep_absolutely_irreducible] th)
    else NO_TAC) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  EXISTS_TAC `(\x. if x IN maximal_unramified_outside
                     (subfield_generated qb {},qb) I S
                   then (g:A->A) x else x)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`;
                   `S:(A->bool)->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN REWRITE_TAC[matrix_action] THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      (try rator(lhs(snd(dest_forall(concl th)))) = `r:(A->A)->K^N^N` with
       Failure _ -> false)
      then REWRITE_TAC[GSYM(SPEC `g:A->A` th)] else NO_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* Taylor-Wiles sets: tw_set qb k r S p n Q says that Q is a finite set of   *)
(* primes q = 1 mod p^n with (q) not in S, r unramified at q, and at every   *)
(* place over q the image of a Frobenius element has trace x + y and         *)
(* determinant x y for two distinct elements x, y of k.                      *)
(* ------------------------------------------------------------------------- *)

let tw_set = new_definition
 `tw_set (qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (S:(A->bool)->bool) p n
         (Q:num->bool) <=>
    FINITE Q /\
    !q. q IN Q
        ==> prime q /\ (q == 1) (mod (p EXP n)) /\
            ~(ideal_generated
               (ring_of_integers (subfield_generated qb {}))
               {ring_of_num qb q} IN S) /\
            galois_rep_unramified_at (subfield_generated qb {},qb) I
              (general_linear_group k) r q /\
            (!(v:A->bool) (m:A->bool) (f:A->A).
                valuation_lies_over qb (v,m) q /\
                is_frobenius_at (subfield_generated qb {},qb) I
                  (v,m) q f
                ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                          ~(x = y) /\
                          ring_matrix_trace k (r f) = ring_add k x y /\
                          ring_matrix_det k (r f) = ring_mul k x y)`;;

the_interface := qbarunram_reps_saved_interface;;
type_invention_error := qbarunram_reps_saved_tie;;
