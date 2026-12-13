(* ========================================================================= *)
(* Restriction between the Galois groups of the maximal extensions of Q      *)
(* unramified outside two sets of primes.                                    *)
(*                                                                           *)
(* For a set S of primes of the ring of integers of Q let K_S be the         *)
(* compositum of the finite extensions of Q inside an algebraic closure qb   *)
(* that are unramified outside S (maximal_unramified_outside), and G_S its   *)
(* Galois group over Q with the Krull topology. For S inside S' the          *)
(* restriction res takes an automorphism f to the map that is f on K_S and   *)
(* the identity elsewhere.                                                   *)
(*                                                                           *)
(*  OPEN_MAP_COMPACT_GROUP_EPIMORPHISM                                       *)
(*      a continuous epimorphism of a compact topological group onto a       *)
(*      Hausdorff topological group is an open map                           *)
(*  QBAR_UNRAMIFIED_OUTSIDE_RESTRICTION_SUPERSET                             *)
(*      res is a continuous open epimorphism of G_S' onto G_S, and res on    *)
(*      K_S after res on K_S' is res on K_S                                  *)
(*  QBAR_UNRAMIFIED_OUTSIDE_SCALAR_ENDOMORPHISMS_SUPERSET                    *)
(*      a representation into GL_2(k) that factors through res and has only  *)
(*      scalar endomorphisms as a module of G_S has only scalar              *)
(*      endomorphisms as a module of G_S'                                    *)
(*  QBAR_UNRAMIFIED_OUTSIDE_SUPERSET_TRACE_ZERO_DISCRETE                     *)
(*      if the representation is a discrete module of G_S, then its          *)
(*      endomorphisms of trace zero are a discrete module of G_S' under      *)
(*      conjugation                                                          *)
(*                                                                           *)
(* The statements and proofs are those of FLT/twtower.ml and                 *)
(* FLT/twtowerh1.ml, where these lemmas stand among the deformation          *)
(* rings of a tower of levels; here they need the files on the extensions    *)
(* unramified outside a set only (through FLT/twprimesq.ml).                 *)
(* ========================================================================= *)

let qbarunram_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/twprimesq.ml";;
type_invention_error := qbarunram_saved_tie;;

let qbarunram_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A continuous epimorphism from a compact group onto a Hausdorff group is   *)
(* closed, hence a quotient map; the preimage of the image of an open set u  *)
(* is the union of the translates of u by the kernel.                        *)
(* ------------------------------------------------------------------------- *)

let OPEN_MAP_COMPACT_GROUP_EPIMORPHISM = prove
 (`!G (top:A topology) H (top':B topology) f.
        topological_group G top /\ topological_group H top' /\
        compact_space top /\ hausdorff_space top' /\
        group_epimorphism(G,H) f /\ continuous_map(top,top') f
        ==> open_map (top,top') f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:A group) /\
                topspace top' = group_carrier(H:B group)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `quotient_map (top,top') (f:A->B)` MP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_CLOSED_IMP_QUOTIENT_MAP THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_CLOSED_MAP];
    REWRITE_TAC[quotient_map] THEN DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  DISCH_TAC THEN REWRITE_TAC[open_map] THEN
  X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (f:A->B) u`) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ f x IN IMAGE f u} =
    UNIONS (IMAGE (right_coset (G:A group) u) (group_kernel(G,H:B group) f))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE;
                RIGHT_COSET_AS_IMAGE; IN_IMAGE; group_kernel] THEN
    X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `group_mul G (group_inv G y) (x:A)` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL_LINV THEN ASM SET_TAC[];
        EXISTS_TAC `y:A` THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID]];
      DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `y:A` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RID THEN ASM SET_TAC[]];
    MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`;
                   `top:A topology`;
                   `a:A`;
                   `u:A->bool`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction from G_S' to G_S for S inside S'.                             *)
(* ------------------------------------------------------------------------- *)

let QBAR_UNRAMIFIED_OUTSIDE_RESTRICTION_SUPERSET = prove
 (`!(qb:A ring) (S:(A->bool)->bool) S'.
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        S SUBSET S'
        ==>
         group_epimorphism(galois_group(subfield_generated qb {},
                                        subfield_generated qb
                                         (maximal_unramified_outside
                                           (subfield_generated qb {},
                                            qb) I S')) I,
                           galois_group(subfield_generated qb {},
                                        subfield_generated qb
                                         (maximal_unramified_outside
                                           (subfield_generated qb {},
                                            qb) I S)) I)
         (\f x. if x IN maximal_unramified_outside
           (subfield_generated qb {},qb) I S then f x else x) /\
            continuous_map(krull_topology(subfield_generated qb {},
                                          subfield_generated qb
                                           (maximal_unramified_outside
                                             (subfield_generated qb {},
                                              qb) I S')) I,
                           krull_topology(subfield_generated qb {},
                                          subfield_generated qb
                                           (maximal_unramified_outside
                                             (subfield_generated qb {},
                                              qb) I S)) I)
             (\f x. if x IN maximal_unramified_outside
               (subfield_generated qb {},qb) I S then f x else x) /\
            open_map (krull_topology(subfield_generated qb {},
                                     subfield_generated qb
                                      (maximal_unramified_outside
                                        (subfield_generated qb {},qb) I
                                        S')) I,
                      krull_topology(subfield_generated qb {},
                                     subfield_generated qb
                                      (maximal_unramified_outside
                                        (subfield_generated qb {},qb) I
                                        S)) I)
             (\f x. if x IN maximal_unramified_outside
               (subfield_generated qb {},qb) I S then f x else x) /\
            (\f x. if x IN maximal_unramified_outside
              (subfield_generated qb {},qb) I S then f x else x) o
            (\f x. if x IN maximal_unramified_outside
              (subfield_generated qb {},qb) I S' then f x else x) =
            (\f x. if x IN maximal_unramified_outside
              (subfield_generated qb {},qb) I S then f x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `maximal_unramified_outside (subfield_generated qb {},qb) I
      S SUBSET maximal_unramified_outside (subfield_generated qb {},qb)
      I (S':(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!g:A->
      A. (\f x. if x IN maximal_unramified_outside
           (subfield_generated qb {},qb) I S then f x else x)
      ((\f x. if x IN maximal_unramified_outside
         (subfield_generated qb {},qb) I S' then f x else x) g) =
      (\f x. if x IN maximal_unramified_outside
        (subfield_generated qb {},qb) I S then f x else x) g`
  (LABEL_TAC "comp") THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`;
                 `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`;
                 `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  MP_TAC(ISPECL [`I:A->A`;
                 `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`;
                 `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`qb:A ring`;
                 `{}:A->bool`;
                 `S':(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  MP_TAC(ISPECL [`qb:A ring`;
                 `{}:A->bool`;
                 `S:(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; RING_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
    `group_homomorphism(galois_group(subfield_generated qb {},
                                     subfield_generated qb
                                      (maximal_unramified_outside
                                        (subfield_generated qb {},qb) I
                                        S')) I,
                        galois_group(subfield_generated qb {},
                                     subfield_generated qb
                                      (maximal_unramified_outside
                                        (subfield_generated qb {},qb) I
                                        (S:(A->bool)->bool))) I)
      (\f x. if x IN maximal_unramified_outside
        (subfield_generated qb {},qb) I S then f x else x)`
          ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[group_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `group_epimorphism(galois_group(subfield_generated qb {},
                                    subfield_generated qb
                                     (maximal_unramified_outside
                                       (subfield_generated qb {},qb) I
                                       S')) I,
                       galois_group(subfield_generated qb {},
                                    subfield_generated qb
                                     (maximal_unramified_outside
                                       (subfield_generated qb {},qb) I
                                       (S:(A->bool)->bool))) I)
      (\f x. if x IN maximal_unramified_outside
        (subfield_generated qb {},qb) I S then f x else x)`
          ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_epimorphism] o
      check (fun th -> rand(concl th) =
               `(\f x. if x IN maximal_unramified_outside
                  (subfield_generated qb {},qb) I (S:(A->bool)->bool)
                  then f x else x)`)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:A->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
      `(\f x. if x IN maximal_unramified_outside
         (subfield_generated qb {},qb) I (S':(A->bool)->bool) then f x
         else x) s` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `y:A->
                                                                     A`)) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism] o
        check (fun th -> rand(concl th) =
                 `(\f x. if x IN maximal_unramified_outside
                    (subfield_generated qb {},qb) I
                    (S':(A->bool)->bool) then f x else x)`)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `continuous_map(krull_topology(subfield_generated qb {},
                                   subfield_generated qb
                                    (maximal_unramified_outside
                                      (subfield_generated qb {},qb) I
                                      S')) I,
                    krull_topology(subfield_generated qb {},
                                   subfield_generated qb
                                    (maximal_unramified_outside
                                      (subfield_generated qb {},qb) I
                                      (S:(A->bool)->bool))) I)
      (\f x. if x IN maximal_unramified_outside
        (subfield_generated qb {},qb) I S then f x else x)`
          ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`krull_topology(subfield_generated (qb:A ring)
                                          {},qb) I`;
                         `krull_topology(subfield_generated qb {},
                                         subfield_generated qb
                                          (maximal_unramified_outside
                                            (subfield_generated qb {},
                                             qb) I (S':(A->bool)->bool))) I`;
                         `krull_topology(subfield_generated qb {},
                                         subfield_generated qb
                                          (maximal_unramified_outside
                                            (subfield_generated qb {},
                                             qb) I (S:(A->bool)->bool))) I`;
                         `(\f x. if x IN maximal_unramified_outside
                            (subfield_generated qb {},qb) I
                            (S':(A->bool)->bool) then f x else x)`;
                         `(\f x. if x IN maximal_unramified_outside
                            (subfield_generated qb {},qb) I
                            (S:(A->bool)->bool) then f x else x)`]
      CONTINUOUS_COMPOSE_QUOTIENT_MAP) THEN
    SUBGOAL_THEN
      `(\f x. if x IN maximal_unramified_outside
         (subfield_generated qb {},qb) I S then f x else x) o
       (\f x. if x IN maximal_unramified_outside
         (subfield_generated qb {},qb) I (S':(A->bool)->bool) then f x
         else x) =
       (\f x. if x IN maximal_unramified_outside
         (subfield_generated qb {},qb) I S then f x else x)`
           SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN MAP_EVERY X_GEN_TAC [`g:A->A`;
                                                               `x:A`] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC CONTINUOUS_CLOSED_IMP_QUOTIENT_MAP THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`] PROFINITE_GALOIS_GROUP) THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`;
                   `S':(A->bool)->bool`]
      PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; profinite_group] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_CLOSED_MAP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                         [topological_group] o
      check (fun th -> can (find_term ((=) "topological_group" o name_of))
             (concl th) &&
                       not (is_imp (concl th))))) THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[group_epimorphism];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC;
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN MAP_EVERY X_GEN_TAC [`g:A->A`;
                                                             `x:A`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
  MATCH_MP_TAC(ISPECL [`galois_group(subfield_generated qb {},
                                     subfield_generated qb
                                      (maximal_unramified_outside
                                        (subfield_generated qb {},qb) I
                                        (S':(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated qb {},
                                       subfield_generated qb
                                        (maximal_unramified_outside
                                          (subfield_generated qb {},qb)
                                          I (S':(A->bool)->bool))) I`;
                       `galois_group(subfield_generated qb {},
                                     subfield_generated qb
                                      (maximal_unramified_outside
                                        (subfield_generated qb {},qb) I
                                        (S:(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated qb {},
                                       subfield_generated qb
                                        (maximal_unramified_outside
                                          (subfield_generated qb {},qb)
                                          I (S:(A->bool)->bool))) I`;
                       `(\f x. if x IN maximal_unramified_outside
                          (subfield_generated qb {},qb) I
                          (S:(A->bool)->bool) then f x else x)`]
    OPEN_MAP_COMPACT_GROUP_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:A->A`;
                 `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`;
                 `S':(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`;
                 `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`;
                 `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[profinite_group]);;

(* ------------------------------------------------------------------------- *)
(* Scalar endomorphisms pass from G_S to G_S' (restriction is onto).         *)
(* ------------------------------------------------------------------------- *)

let QBAR_UNRAMIFIED_OUTSIDE_SCALAR_ENDOMORPHISMS_SUPERSET = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (S:(A->bool)->bool) S'.
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        S SUBSET S' /\
        (!g. r g = r
          (\x. if x IN maximal_unramified_outside
            (subfield_generated qb {},qb) I S then g x else x)) /\
        (!f. group_module_homomorphism k
          (galois_group(subfield_generated qb {},subfield_generated qb
                         (maximal_unramified_outside
                           (subfield_generated qb {},qb) I S)) I)
          (free_module k {i:num | i < 2},free_module k {i:num | i < 2})
          (matrix_action k (r:(A->A)->K^2^2),matrix_action k (r:(A->A)->K^2^2))
          f
             ==> ?lam. lam IN ring_carrier k /\
                       !y. y IN
                        group_carrier(FST(free_module k {i:num | i < 2}))
                           ==> f y = SND(free_module k {i:num | i < 2}) lam y)
        ==> (!f. group_module_homomorphism k
              (galois_group(subfield_generated qb {},subfield_generated
                             qb (maximal_unramified_outside
                                  (subfield_generated qb {},qb) I S'))
                I) (free_module k {i:num | i < 2},free_module k {i:num | i <
                  2})
              (matrix_action k (r:(A->A)->K^2^2),matrix_action k
                (r:(A->A)->K^2^2)) f
             ==> ?lam. lam IN ring_carrier k /\
                       !y. y IN
                        group_carrier(FST(free_module k {i:num | i < 2}))
                           ==> f y = SND(free_module k {i:num | i < 2}) lam
                             y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:(num->K)->num->K` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `x:num->K`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`;
                 `S:(A->bool)->bool`;
                 `S':(A->bool)->bool`]
    QBAR_UNRAMIFIED_OUTSIDE_RESTRICTION_SUPERSET) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `g:A->A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN
    (X_CHOOSE_THEN `h:A->A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
    `!y. matrix_action k (r:(A->A)->K^2^2)
      (\x. if x IN maximal_unramified_outside
        (subfield_generated qb {},qb) I S then h x else x) y =
      matrix_action k r h y`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[matrix_action] THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      (try rator(lhs(snd(dest_forall(concl th)))) = `r:(A->A)->K^2^2` with
       Failure _ -> false)
      then REWRITE_TAC[GSYM(SPEC `h:A->A` th)] else NO_TAC);
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphisms of trace zero as a discrete module of G_S' (the         *)
(* pullback of a discrete module along the continuous restriction).          *)
(* ------------------------------------------------------------------------- *)

let QBAR_UNRAMIFIED_OUTSIDE_SUPERSET_TRACE_ZERO_DISCRETE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (S:(A->bool)->bool) S'
    (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
         (subfield_generated qb {},subfield_generated qb
           (maximal_unramified_outside (subfield_generated qb {},qb) I
             S)) I /\
        top' = krull_topology
         (subfield_generated qb {},subfield_generated qb
           (maximal_unramified_outside (subfield_generated qb {},qb) I
             S)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I S then f x else x) /\
        field k /\ ~(ring_char k divides 2) /\
        discrete_group_module k G' top' (free_module k {i:num | i < 2})
          (matrix_action k r) /\
        (!g. r g = r (res g)) /\ S SUBSET S'
        ==> discrete_group_module k
              (galois_group(subfield_generated qb {},
                 subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I S')) I)
              (krull_topology(subfield_generated qb {},
                 subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I S')) I)
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action
                (galois_group(subfield_generated qb {},
                   subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I S')) I)
                (free_module k {i:num | i < 2}) (matrix_action k r)
                (matrix_action k r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; FINITE_NUMSEG_LT;
                  CARD_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `matrix_action k (r:(A->A)->K^2^2) =
    (\g. matrix_action k r ((res:(A->A)->A->A) g))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `res:(A->A)->A->A`)) (concl th)) th)]);
    ALL_TAC] THEN
  MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
  MAP_EVERY EXISTS_TAC [`G':(A->A)group`; `top':(A->A)topology`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`]
      QBAR_UNRAMIFIED_OUTSIDE_RESTRICTION_SUPERSET) THEN
    ASM_SIMP_TAC[group_epimorphism];
    MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`]
      QBAR_UNRAMIFIED_OUTSIDE_RESTRICTION_SUPERSET) THEN
    ASM_SIMP_TAC[]]);;

the_interface := qbarunram_saved_interface;;
type_invention_error := qbarunram_saved_tie;;
