(* ========================================================================= *)
(* Norms at an inert place. For a cyclic extension l/k of prime degree with  *)
(* one prime w above v, unramified: the completed tensor is L_w, sigma acts  *)
(* on it by an automorphism theta of order [L:K], and a matrix c of          *)
(* GL_2(K_v) whose characteristic discriminant is not a square in K_v and    *)
(* whose determinant has valuation divisible by [L:K] is a norm from GL_2 of *)
(* the tensor. Quadratic rings quadratic_ring r (p,q) (Elliptic/algebra.ml)  *)
(* model K_v[X]/(X^2 - p X - q). Copies: QUADRATIC_RING_HOMOMORPHISM_MAP (of *)
(* QUADRATIC_RING_HOMOMORPHISM, Elliptic/hasse.ml), QUADRATIC_RING_EVAL0_HOM *)
(* and QUADRATIC_RING_EVAL_HOM (of ECFSUBST_QUADRATIC_EVAL0/_EVAL,           *)
(* Elliptic/eccomp.ml), QUADRATIC_RING_NUMBER_FIELD                          *)
(* (NF_QUADRATIC_NUMBER_FIELD of Elliptic/nftwist.ml plus the degree).       *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/flatness.ml";;
needs "Elliptic/algebra.ml";;
needs "FLT/semilocalcomp.ml";;
needs "FLT/twistednorm.ml";;
needs "FLT/twistedcutshift.ml";;
needs "FLT/basechangenorm.ml";;

let basechangeinert_saved_interface = !the_interface;;
prioritize_num();;

(* The Galois group on a one-prime fibre; adelic components. *)
let GALOIS_GROUP_IMAGE_PRIME_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg:B->B) (P:B->bool).
        number_field l /\
        prime_ideal (ring_of_integers k) v /\
        sg IN group_carrier(galois_group(k,l) h) /\
        P IN prime_fibre (k,l) h v
        ==> IMAGE sg P IN prime_fibre (k,l) h v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`; `P:B->bool`]
      GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) a` THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `v:A->bool`]
        PRIME_IDEAL_IMP_SUBSET) THEN
      UNDISCH_TAC `(a:A) IN v` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `sg IN group_carrier(galois_group(k:A ring,l:B ring) h)`
         THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `IMAGE (h:A->B) v SUBSET P` THEN
      UNDISCH_TAC `(a:A) IN v` THEN SET_TAC[]]]);;

let FIELD_RING_HOMOMORPHISM_IMP_MONOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        field k /\ field l /\ ring_homomorphism(k,l) h
        ==> ring_monomorphism(k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 (k:A ring)`) THEN REWRITE_TAC[RING_1] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let ADIC_COMPLETION_FIELD_HOM_GALOIS_FINITE_ADELE_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (w:B->bool) x.
        number_field l /\
        sg IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers l) w /\ ~(w = {ring_0 l}) /\
        IMAGE sg w = w /\ x IN ring_carrier l
        ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
              sg w w (finite_adele_map (ring_of_integers l,l) I x w) =
            finite_adele_map (ring_of_integers l,l) I (sg x) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `finite_adele_map (ring_of_integers l,l) I (x:B)`;
                 `w:B->bool`; `w:B->bool`]
    FINITE_ADELE_GALOIS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w:B->bool`]
    GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `sg:B->B`; `l:B ring`; `l:B ring`; `I:B->B`; `I:B->B`;
                 `sg:B->B`; `x:B`]
    FINITE_ADELE_TRANSPORT_MAP) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; I_THM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* Galois form. The isomorphism is the projection to the one factor; theta *)
(* of order n = [L:K] prime is written theta^n = 1 and theta <> 1.         *)
let EXISTS_EXTENSION_ALGEQUIV_ADICCOMPLETION_OF_ISFIELD_TENSOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) kv (sg:B->B).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
      sg IN group_carrier(galois_group(k,l) h) /\
      ~(sg = group_id(galois_group(k,l) h)) /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) h v
           ==> ramification_index (ring_of_integers k,ring_of_integers l)
                 h P = 1) /\
      kv = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
      field(completion_fibre (k,l) h v)
      ==> ?w. prime_fibre (k,l) h v = {w} /\
              !lw hw.
                lw = fraction_ring(adic_completion_ring
                                     (ring_of_integers l) w) /\
                hw = adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h v w
                ==> ?th.
                      ring_isomorphism (completion_fibre (k,l) h v,lw)
                        (\x. x w) /\
                      (!x. x IN ring_carrier l
                           ==> completion_fibre_map (k,l) h v x w =
                               finite_adele_map (ring_of_integers l,l) I x w)
                                   /\
                      ring_automorphism lw th /\
                      (!x. x IN ring_carrier(completion_fibre (k,l) h v)
                           ==> sigma_tensor (k,l) h v sg x w = th(x w)) /\
                      (!y. y IN ring_carrier lw
                           ==> ITER (extension_degree(k,l) h) th y = y) /\
                      ~(!y. y IN ring_carrier lw ==> th y = y) /\
                      (!y. y IN ring_carrier lw
                           ==> (th y = y <=>
                                ?a. a IN ring_carrier kv /\ y = hw a)) /\
                      extension_degree(kv,lw) hw = extension_degree(k,l) h /\
                      residue_degree (ring_of_integers k,ring_of_integers l)
                        h w =
                      extension_degree(k,l) h`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `kv:((num->A->bool)#(num->A->bool)->bool)ring`]
    COMPLETION_FIBRE_FIELD_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`lw:((num->B->bool)#(num->B->bool)->bool)ring`;
      `hw:((num->A->bool)#(num->A->bool)->bool)->(num->B->bool)#(num->B->
      bool)->bool`] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN `IMAGE (sg:B->B) w = w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`;
       `w:B->bool`]
      GALOIS_GROUP_IMAGE_PRIME_FIBRE) THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers l) (w:B->bool) /\ IMAGE
      (h:A->B) v SUBSET w`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(w:B->bool) IN {w}`) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]
        THEN ASSUME_TAC th) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  ASM_REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  SUBGOAL_THEN `~(w = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fraction_field_map (ring_of_integers l,l) I
       (fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (ring_fractionate (adic_completion_ring (ring_of_integers l) w)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) w) a} o
       adic_completion_ring_map (ring_of_integers l) w) =
    (\x. finite_adele_map (ring_of_integers l,l) I x (w:B->bool))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT STRIP_TAC) THEN
  (RULE_ASSUM_TAC BETA_RULE) THEN
  ((SUBGOAL_THEN `group_carrier(decomposition_group(k,l) (h:A->B) w) =
                group_carrier(galois_group(k,l) h)` ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `f:B->B` THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `f:B->B`;
        `w:B->bool`]
      GALOIS_GROUP_IMAGE_PRIME_FIBRE) THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC])) THEN
  (SUBGOAL_THEN `finite_extension(k,l) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] EXTENSION_DEGREE_EQ_0)
       THEN
    ASM_SIMP_TAC[field_extension; NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ] THEN
    ASM_SMT_TAC[FIELD_RING_HOMOMORPHISM_IMP_MONOMORPHISM;
        NUMBER_FIELD_IMP_FIELD];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
                CARD(group_carrier(galois_group(k,l) h)) =
                    extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GSYM GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ramification_index (ring_of_integers k,ring_of_integers l)
      (h:A->B) w = 1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `!P. P IN prime_fibre (k,l) (h:A->B) v
                     ==> ramification_index (ring_of_integers
                         k,ring_of_integers l) h P = 1` THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN
        REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `residue_degree (ring_of_integers k,ring_of_integers l)
      (h:A->B) w =
                extension_degree(k,l) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  SUBGOAL_THEN `finite_extension
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) v w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers
       k,ring_of_integers l) (h:A->B) v w`;
                   `fraction_ring (adic_completion_ring (ring_of_integers k)
                       (v:A->bool))`;
                   `fraction_ring (adic_completion_ring (ring_of_integers l)
                       (w:B->bool))`]
      EXTENSION_DEGREE_EQ_0) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC]) THEN
  ((SUBGOAL_THEN
   `FINITE(group_carrier(galois_group
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) v w))) /\
    CARD(group_carrier(galois_group
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h v
          w))) =
    extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`decomposition_group (k,l) (h:A->B) w`;
   `galois_group
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) v w)`]
   ISOMORPHIC_GROUP_ORDER) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISJ1_TAC THEN UNDISCH_TAC `FINITE(group_carrier(galois_group(k,l)
              (h:A->B)))` THEN
  UNDISCH_TAC `group_carrier(decomposition_group(k,l) (h:A->B) w) =
                group_carrier(galois_group(k,l) h)` THEN
  SIMP_TAC[]];
        DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `CARD(group_carrier(galois_group(k,l) (h:A->B))) =
      extension_degree(k,l) h` THEN
  UNDISCH_TAC `group_carrier(decomposition_group(k,l) (h:A->B) w) =
                group_carrier(galois_group(k,l) h)` THEN
  SIMP_TAC[]]];
    ALL_TAC])) THEN
  (SUBGOAL_THEN
   `galois_extension
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) v w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers
       k,ring_of_integers l) (h:A->B) v w`;
                   `fraction_ring (adic_completion_ring (ring_of_integers k)
                       (v:A->bool))`;
                   `fraction_ring (adic_completion_ring (ring_of_integers l)
                       (w:B->bool))`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC
     `CARD(group_carrier(galois_group
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) v w))) =
      extension_degree(k,l) h` THEN
    UNDISCH_TAC
     `extension_degree
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) v w) =
      extension_degree(k,l) h` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. if x IN ring_carrier(fraction_ring (adic_completion_ring
       (ring_of_integers l) w))
         then adic_completion_field_hom (ring_of_integers l,ring_of_integers
             l)
                (sg:B->B) w w x
         else x) IN
    group_carrier(galois_group
      (fraction_ring (adic_completion_ring (ring_of_integers k) v),
       fraction_ring (adic_completion_ring (ring_of_integers l) w))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) v w))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
       THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `sg:B->B`) THEN
    UNDISCH_TAC `group_carrier(decomposition_group(k,l) (h:A->B) w) =
                 group_carrier(galois_group(k,l) h)` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    SIMP_TAC[];
    ALL_TAC]) THEN
  (EXISTS_TAC
   `\x. if x IN ring_carrier(fraction_ring (adic_completion_ring
       (ring_of_integers l) w))
        then adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
               (sg:B->B) w w x
        else x` THEN
  MP_TAC(ASSUME `residue_degree (ring_of_integers k,ring_of_integers l)
      (h:A->B) w =
                extension_degree(k,l) h`) THEN
  SIMP_TAC[]) THEN
  (SUBGOAL_THEN
   `~(!y. y IN ring_carrier(fraction_ring (adic_completion_ring
       (ring_of_integers l) w))
          ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers
              l)
                (sg:B->B) w w y = y)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism])
        THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(sg = group_id(galois_group(k,l) (h:A->B)))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ASSUME `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)
        THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
     [ALL_TAC; ASM_SMT_TAC[permutes]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w:B->bool`;
        `x:B`]
      ADIC_COMPLETION_FIELD_HOM_GALOIS_FINITE_ADELE_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o BETA_RULE o check (is_forall o concl)) THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC]) THEN
  (DISCH_THEN(K ALL_TAC) THEN CONJ_TAC THENL
   [MP_TAC(ASSUME
     `(\x. if x IN ring_carrier(fraction_ring (adic_completion_ring
         (ring_of_integers l) w))
           then adic_completion_field_hom (ring_of_integers
               l,ring_of_integers l)
                  (sg:B->B) w w x
           else x) IN
      group_carrier(galois_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) v),
         fraction_ring (adic_completion_ring (ring_of_integers l) w))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
            (h:A->B) v w))`) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN
    ASM_REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN_SING] THEN
    REWRITE_TAC[FORALL_UNWIND_THM2] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[sigma_tensor; RESTRICTION; IN_SING] THEN
    MATCH_MP_TAC FINITE_ADELE_GALOIS_COMPONENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP GROUP_POW_GROUP_ORDER
      (CONJ (ASSUME `(\x. if x IN ring_carrier(fraction_ring
          (adic_completion_ring
                                   (ring_of_integers l) w))
           then adic_completion_field_hom (ring_of_integers
               l,ring_of_integers l)
                  (sg:B->B) w w x
           else x) IN group_carrier(galois_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) v),
         fraction_ring (adic_completion_ring (ring_of_integers l) w))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) v w))`)
            (ASSUME `FINITE(group_carrier(galois_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) v),
         fraction_ring (adic_completion_ring (ring_of_integers l) w))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) v w)))`))) THEN
    REWRITE_TAC[ASSUME `CARD(group_carrier(galois_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) v),
         fraction_ring (adic_completion_ring (ring_of_integers l) w))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) v w))) = extension_degree(k,l) h`] THEN
    REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER; GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o C AP_THM `y:(num->B->bool)#(num->B->bool)->bool`) THEN
    REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `fixed_field (fraction_ring (adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))) {(\x. if x IN
      ring_carrier(fraction_ring (adic_completion_ring
                                   (ring_of_integers l) w))
           then adic_completion_field_hom (ring_of_integers
               l,ring_of_integers l)
                  (sg:B->B) w w x
           else x)} = IMAGE (adic_completion_field_hom (ring_of_integers (k:A
               ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool)
               (w:B->bool)) (ring_carrier(fraction_ring (adic_completion_ring
               (ring_of_integers (k:A ring)) (v:A->bool))))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (w:B->bool)`;
       `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))`; `fraction_ring (adic_completion_ring (ring_of_integers
       (l:B ring)) (w:B->bool))`] FIXED_FIELD_GALOIS_GROUP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (w:B->bool)`;
        `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))`; `fraction_ring (adic_completion_ring (ring_of_integers
        (l:B ring)) (w:B->bool))`; `{(\x. if x IN ring_carrier(fraction_ring
        (adic_completion_ring
                                   (ring_of_integers l) w))
           then adic_completion_field_hom (ring_of_integers
               l,ring_of_integers l)
                  (sg:B->B) w w x
           else x)}`]
      FIXED_FIELD_SUBGROUP_GENERATED) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SING_SUBSET] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CYCLIC_PRIME_ORDER_GROUP THEN
    REWRITE_TAC[ASSUME `FINITE(group_carrier(galois_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) v),
         fraction_ring (adic_completion_ring (ring_of_integers l) w))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) v w)))`;
                ASSUME `CARD(group_carrier(galois_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) v),
         fraction_ring (adic_completion_ring (ring_of_integers l) w))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) v w))) = extension_degree(k,l) h`;
                ASSUME `(\x. if x IN ring_carrier(fraction_ring
                    (adic_completion_ring
                                   (ring_of_integers l) w))
           then adic_completion_field_hom (ring_of_integers
               l,ring_of_integers l)
                  (sg:B->B) w w x
           else x) IN group_carrier(galois_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) v),
         fraction_ring (adic_completion_ring (ring_of_integers l) w))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) v w))`] THEN
    CONJ_TAC THENL [DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(!y. y IN ring_carrier(fraction_ring (adic_completion_ring
         (ring_of_integers (l:B ring)) (w:B->bool)))
            ==> adic_completion_field_hom (ring_of_integers
                l,ring_of_integers l)
                  (sg:B->B) w w y = y)` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `z:(num->B->bool)#(num->B->bool)->bool` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C AP_THM
        `z:(num->B->bool)#(num->B->bool)->bool`) THEN
    REWRITE_TAC[I_THM] THEN
    REWRITE_TAC[ASSUME `(z:(num->B->bool)#(num->B->bool)->bool) IN
        ring_carrier(fraction_ring (adic_completion_ring (ring_of_integers
        (l:B ring)) (w:B->bool)))`];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:(num->B->bool)#(num->B->bool)->bool` o
             GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[fixed_field; IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[IN_IMAGE; ASSUME `(y:(num->B->bool)#(num->B->bool)->bool) IN
      ring_carrier(fraction_ring (adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool)))`] THEN
  MESON_TAC[]));;

(* A field tensor has exactly one prime above v. *)
let COMPLETION_FIBRE_FIELD_SINGLETON = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool).
        number_field l /\ prime_fibre (k,l) h v = {w} /\ ~(w = {ring_0 l})
        ==> field(completion_fibre (k,l) h v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers l) (w:B->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k,l) (h:A->B) v` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_SING]; SIMP_TAC[prime_fibre; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\P:B->bool. fraction_ring(adic_completion_ring
                               (ring_of_integers (l:B ring)) P)`;
                 `w:B->bool`] ISOMORPHIC_PRODUCT_RING_SING) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_RING_FIELDNESS th])
      THEN
  MATCH_MP_TAC FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS THEN
  ASM_REWRITE_TAC[]);;

(* Quadratic rings: matrices, maps, iterated norms, number fields. *)
let QUADRATIC_RING_MATRIX_MUL = prove
 (`!(s:B ring) (C:B^2^2) x1 y1 x2 y2.
     ring_matrix s C /\ x1 IN ring_carrier s /\ y1 IN ring_carrier s /\
     x2 IN ring_carrier s /\ y2 IN ring_carrier s
     ==> ring_matrix_mul s
          ((lambda i j. ring_add s (if i = j then x1 else ring_0 s)
                          (ring_mul s y1 (C$i$j))):B^2^2)
          ((lambda i j. ring_add s (if i = j then x2 else ring_0 s)
                          (ring_mul s y2 (C$i$j))):B^2^2) =
         (lambda i j.
            ring_add s
             (if i = j
              then FST(ring_mul (quadratic_ring s
                       (ring_neg s (ring_matrix_trace s C),
                        ring_neg s (ring_matrix_det s C))) (x1,y1) (x2,y2))
              else ring_0 s)
             (ring_mul s
               (SND(ring_mul (quadratic_ring s
                       (ring_neg s (ring_matrix_trace s C),
                        ring_neg s (ring_matrix_det s C))) (x1,y1) (x2,y2)))
               (C$i$j))):B^2^2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(C:B^2^2)$1$1 IN ring_carrier s /\ C$1$2 IN ring_carrier s /\
                C$2$1 IN ring_carrier s /\ C$2$2 IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_neg s (ring_add s ((C:B^2^2)$1$1)
      (C$2$2))`;
    `ring_neg s (ring_sub s (ring_mul s ((C:B^2^2)$1$1) (C$2$2))
       (ring_mul s (C$1$2) (C$2$1)))`] QUADRATIC_RING_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_SUB; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ring_matrix_mul; DIMINDEX_2] THEN
  REWRITE_TAC[NUMSEG_CONV `1..2`] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; ARITH_EQ] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_0; RING_SUB; RING_NEG] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let QUADRATIC_RING_HOMOMORPHISM_MAP = prove
 (`!(r:A ring) (s:B ring) (f:A->B) p q.
     ring_homomorphism(r,s) f /\ p IN ring_carrier r /\ q IN ring_carrier r
     ==> ring_homomorphism(quadratic_ring r (p,q),quadratic_ring s (f p,f q))
           (\(x,y). f x,f y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(f:A->B) p IN ring_carrier s /\ f q IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism; QUADRATIC_RING_CLAUSES; SUBSET;
               FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_NEG; RING_0; RING_1;
               RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_ADD;
               RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_NEG;
               RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[PAIR_EQ; ring_sub] THEN
  SUBGOAL_THEN `ring_add r (ring_mul r p1 p2') (ring_mul r p1' (p2:A)) IN
                ring_carrier r /\
                ring_neg r (ring_mul r p (ring_mul r p2 p2')) IN
                ring_carrier r` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG]);;

let RING_PRODUCT_ITER_LT_SUC = prove
 (`!(r:A ring) f x m.
     ring_homomorphism(r,r) f /\ x IN ring_carrier r
     ==> ring_product r {i | i < SUC m} (\i. ITER i f x) =
         ring_mul r x (f(ring_product r {i | i < m} (\i. ITER i f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (f:A->A) x IN ring_carrier r` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{i | i < SUC m} = 0 INSERT IMAGE SUC {i | i < m}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    INDUCT_TAC THEN REWRITE_TAC[LT_0; NOT_SUC; SUC_INJ; LT_SUC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT;
               IN_IMAGE; ARITH_RULE `!x. ~(0 = SUC x)`] THEN
  SIMP_TAC[RING_PRODUCT_IMAGE; SUC_INJ] THEN
  REWRITE_TAC[ITER; o_DEF] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\i. ITER i (f:A->A) x`; `{i:num | i < m}`]
   (MATCH_MP RING_HOMOMORPHISM_PRODUCT
     (ASSUME `ring_homomorphism (r:A ring,r) f`))) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; o_DEF] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let QUADRATIC_RING_SIGMA_NORM_POW_MATRIX = prove
 (`!(s:B ring) (th:B->B) (C:B^2^2) p q n u.
     ring_homomorphism(s,s) th /\ ring_matrix s C /\
     ring_matrix_map th C = C /\
     p = ring_neg s (ring_matrix_trace s C) /\
     q = ring_neg s (ring_matrix_det s C) /\
     ring_unit (quadratic_ring s (p,q)) u /\
     ring_product (quadratic_ring s (p,q)) {i | i < n}
       (\i. ITER i (\(x,y). th x,th y) u) = (ring_0 s,ring_1 s)
     ==> ?d. d IN group_carrier(general_linear_group s) /\
             sigma_norm_pow (general_linear_group s) (ring_matrix_map th) n d
                 =
             C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(C:B^2^2)$1$1 IN ring_carrier s /\ C$1$2 IN ring_carrier s /\
                C$2$1 IN ring_carrier s /\ C$2$2 IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix s (C:B^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->B)((C:B^2^2)$1$1) = C$1$1 /\ th(C$1$2) = C$1$2 /\
                th(C$2$1) = C$2$1 /\ th(C$2$2) = C$2$2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix_map (th:B->B) (C:B^2^2) = C` THEN
    SIMP_TAC[ring_matrix_map; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
             ARITH];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier s /\ (q:B) IN ring_carrier s /\
                (th:B->B) p = p /\ th q = q` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix_trace s (C:B^2^2) IN ring_carrier s`
    ASSUME_TAC THENL [REWRITE_TAC[ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `th:B->B`; `C:B^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `th:B->B`; `C:B^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_NEG; RING_MATRIX_DET];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhand(concl th))))) THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `th:B->B`; `p:B`; `q:B`]
    QUADRATIC_RING_HOMOMORPHISM_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a b. u = (a:B,b:B)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier s /\ (b:B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (quadratic_ring s (p,q)) (a:B,b:B)` THEN
    ASM_SIMP_TAC[ring_unit; QUADRATIC_RING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `mq = \x y. (lambda i j. ring_add s (if i = j then x
      else ring_0 s) (ring_mul s y ((C:B^2^2)$i$j))):B^2^2` THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier s /\ y IN ring_carrier s
      ==> ring_matrix s ((mq:B->B->B^2^2) x y)` ASSUME_TAC THENL
   [EXPAND_TAC "mq" THEN
    SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_matrix s (C:B^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x1 y1 x2 y2. x1 IN ring_carrier s /\ y1 IN ring_carrier s /\
      x2 IN ring_carrier s /\ y2 IN ring_carrier s
      ==> ring_matrix_mul s ((mq:B->B->B^2^2) x1 y1) (mq x2 y2) =
          mq (FST(ring_mul (quadratic_ring s (p,q)) (x1,y1) (x2,y2)))
              (SND(ring_mul (quadratic_ring s (p,q)) (x1,y1) (x2,y2)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "mq" THEN EXPAND_TAC "p" THEN
    EXPAND_TAC "q" THEN
    MATCH_MP_TAC QUADRATIC_RING_MATRIX_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier s /\ y IN ring_carrier s
      ==> ring_matrix_map th ((mq:B->B->B^2^2) x y) = mq (th x) (th y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "mq" THEN
    SIMP_TAC[ring_matrix_map; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
             ARITH] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mq:B->B->B^2^2) (ring_1 s) (ring_0 s) = ring_matrix_1 s /\
                mq (ring_0 s) (ring_1 s) = C`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mq" THEN
    SIMP_TAC[ring_matrix_1; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
             ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_RZERO; RING_ADD_LZERO;
                 RING_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ITER i (\(x,y). (th:B->B) x,th y) (a,b) IN
                    ring_carrier(quadratic_ring s (p,q))` ASSUME_TAC THENL
   [SUBGOAL_THEN `!z. z IN ring_carrier(quadratic_ring s (p,q))
        ==> (\(x,y). (th:B->B) x,th y) z IN ring_carrier(quadratic_ring s
            (p,q))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
      ALL_TAC] THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[ITER; QUADRATIC_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_product (quadratic_ring s (p,q)) {i | i < SUC m}
      (\i. ITER i (\(x,y). (th:B->B) x,th y) (a,b)) =
      ring_mul (quadratic_ring s (p,q)) (a,b)
       ((\(x,y). th x,th y) (ring_product (quadratic_ring s (p,q)) {i | i < m}
          (\i. ITER i (\(x,y). th x,th y) (a,b))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_PRODUCT_ITER_LT_SUC THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (mq:B->B->B^2^2)
      (FST(ring_product (quadratic_ring s (p,q)) {i | i < m}
             (\i. ITER i (\(x,y). (th:B->B) x,th y) (a,b))))
      (SND(ring_product (quadratic_ring s (p,q)) {i | i < m}
             (\i. ITER i (\(x,y). (th:B->B) x,th y) (a,b)))) =
      sigma_norm_pow (general_linear_group s) (ring_matrix_map th) m
        (mq a b)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LT; EMPTY_GSPEC; RING_PRODUCT_CLAUSES; sigma_norm_pow;
                  GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
      ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?x0 y0. ring_product (quadratic_ring s (p,q)) {i | i < m}
             (\i. ITER i (\(x,y). (th:B->B) x,th y) (a,b)) = (x0,y0)`
    STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
    SUBGOAL_THEN `(x0:B) IN ring_carrier s /\ (y0:B) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`quadratic_ring s (p,q):(B#B)ring`; `{i:num | i < m}`;
        `\i. ITER i (\(x,y). (th:B->B) x,th y) (a:B,b:B)`] RING_PRODUCT) THEN
      ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(fun ih -> REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP;
      GSYM ih]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(mq:B->B->B^2^2) a b` THEN CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_unit (quadratic_ring s (p,q)) (a:B,b:B)` THEN
    REWRITE_TAC[ring_unit; EXISTS_PAIR_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `d1:B` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(c1:B) IN ring_carrier s /\ (d1:B) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(c1:B,d1:B) IN ring_carrier(quadratic_ring s (p,q))` THEN
      ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `(mq:B->B->B^2^2) a b`;
      `(mq:B->B->B^2^2) c1 d1`] RING_MATRIX_DET_MUL) THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_MATRIX_DET_1] THEN
    DISCH_TAC THEN REWRITE_TAC[RING_MATRIX_DET] THEN
    EXISTS_TAC `ring_matrix_det s ((mq:B->B->B^2^2) c1 d1)` THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[FST; SND] THEN MESON_TAC[]]);;

let QUADRATIC_RING_FIELD_DISCRIMINANT = prove
 (`!(r:A ring) p q.
     field r /\ p IN ring_carrier r /\ q IN ring_carrier r /\
     ~(?a. a IN ring_carrier r /\
           ring_add r (ring_pow r p 2) (ring_mul r (ring_of_num r 4) q) =
           ring_mul r a a)
     ==> field(quadratic_ring r (p,q))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
  REWRITE_TAC[] THEN
  EXISTS_TAC `ring_add r (ring_mul r (ring_of_num r 2) t) (p:A)` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `q:A`)) THEN
  SUBGOAL_THEN `ring_of_num r 4 = ring_mul r (ring_of_num r 2)
                  (ring_of_num (r:A ring) 2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (r:A ring) 2 IN ring_carrier r` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  RING_TAC THEN ASM_SIMP_TAC[RING_OF_NUM; RING_ADD; RING_MUL; RING_POW]);;

(* Square discriminants; transport of norms to the fibre. *)
let QUADRATIC_RING_SPLIT_ITER_NORM_2 = prove
 (`!(s:B ring) (th:B->B) p q al be.
     field s /\ ring_homomorphism(s,s) th /\
     al IN ring_carrier s /\ be IN ring_carrier s /\
     p = ring_neg s (ring_add s al be) /\ q = ring_neg s (ring_mul s al be) /\
     th al = be /\ th be = al /\ ~(al = be) /\ ~(al = ring_0 s)
     ==> ?u. ring_unit (quadratic_ring s (p,q)) u /\
             ring_product (quadratic_ring s (p,q)) {i | i < 2}
               (\i. ITER i (\(x,y). th x,th y) u) = (ring_0 s,ring_1 s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `~(be:B = ring_0 s)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(al:B = ring_0 s)` THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier s /\ (q:B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q:B = ring_0 s)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `ring_sub s al (be:B) IN ring_carrier s /\
                ~(ring_sub s al be = ring_0 s)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?e:B. e IN ring_carrier s /\
                ring_mul s (ring_sub s al be) e = ring_1 s`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv s (ring_sub s al (be:B))` THEN
    ASM_SIMP_TAC[RING_INV] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->B) e IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->B) e = ring_neg s e` ASSUME_TAC THENL
   [MP_TAC(MP (SPECL [`ring_sub s al (be:B)`; `e:B`] (ASSUME
      `!x y. x IN ring_carrier s /\ y IN ring_carrier s
             ==> (th:B->B)(ring_mul s x y) = ring_mul s (th x) (th y)`))
     (CONJ (ASSUME `ring_sub s al (be:B) IN ring_carrier s`)
           (ASSUME `(e:B) IN ring_carrier s`))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(th:B->B)(ring_sub s al be) = ring_sub s be al`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL [`s:B ring`; `al:B`; `be:B`; `e:B`; `(th:B->B) e`]
     (RING_RULE
      `!(r:A ring) a b e f.
         a IN ring_carrier r /\ b IN ring_carrier r /\
         e IN ring_carrier r /\ f IN ring_carrier r /\
         ring_mul r (ring_sub r a b) e = ring_1 r /\
         ring_mul r (ring_sub r b a) f = ring_1 r
         ==> f = ring_neg r e`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub s al (ring_1 s) IN ring_carrier s /\
                ring_sub s be (ring_1 s) IN ring_carrier (s:B ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mul s (ring_sub s al (ring_1 s)) (e:B)) IN ring_carrier
      s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul s (ring_mul s (ring_sub s al (ring_1 s)) (e:B)) be
      IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_sub s (ring_1 s) (ring_mul s (ring_mul s (ring_sub s al
      (ring_1 s)) (e:B)) be)) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mul s (ring_sub s be (ring_1 s)) (ring_neg s (e:B))) IN
      ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_sub s (ring_1 s) (ring_mul s (ring_mul s (ring_sub s be
      (ring_1 s)) (ring_neg s (e:B))) al)) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->B) (ring_mul s (ring_sub s al (ring_1 s)) (e:B)) =
      (ring_mul s (ring_sub s be (ring_1 s)) (ring_neg s (e:B)))` ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->B) (ring_sub s (ring_1 s) (ring_mul s (ring_mul s
      (ring_sub s al (ring_1 s)) (e:B)) be)) = (ring_sub s (ring_1 s)
      (ring_mul s (ring_mul s (ring_sub s be (ring_1 s)) (ring_neg s (e:B)))
      al))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (quadratic_ring s (p,q)) ((ring_sub s (ring_1 s)
      (ring_mul s (ring_mul s (ring_sub s al (ring_1 s)) (e:B))
      be)),(ring_mul s (ring_sub s al (ring_1 s)) (e:B))) ((ring_sub s
      (ring_1 s) (ring_mul s (ring_mul s (ring_sub s be (ring_1 s)) (ring_neg
      s (e:B))) al)),(ring_mul s (ring_sub s be (ring_1 s)) (ring_neg s
      (e:B)))) =
                (ring_0 s,ring_1 s)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
    CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC [`ring_neg s (ring_mul s al be) = (q:B)`;
      `ring_neg s (ring_add s al be) = (p:B)`;
      `ring_mul s (ring_sub s al be) e = ring_1 (s:B ring)`] THEN
    W(fun (asl,w) -> let th = RING_RULE w in
       MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (quadratic_ring s (p,q)) (ring_0 s:B,ring_1 s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv s q IN ring_carrier s /\
                  ring_mul s q (ring_inv s q) = ring_1 (s:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC]
        THEN
    EXISTS_TAC `(ring_mul s p (ring_inv s q),ring_inv s (q:B))` THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_MUL; RING_0; RING_1; PAIR_EQ]
        THEN
    CONJ_TAC THEN
    UNDISCH_TAC `ring_mul s q (ring_inv s q) = ring_1 (s:B ring)` THEN
    W(fun (asl,w) -> let th = RING_RULE w in
       MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(((ring_sub s (ring_1 s) (ring_mul s (ring_mul s (ring_sub s al (ring_1
       s)) (e:B)) be)),(ring_mul s (ring_sub s al (ring_1 s)) (e:B))):B#B) IN
       ring_carrier (quadratic_ring s (p,q)) /\
    (((ring_sub s (ring_1 s) (ring_mul s (ring_mul s (ring_sub s be (ring_1
        s)) (ring_neg s (e:B))) al)),(ring_mul s (ring_sub s be (ring_1 s))
        (ring_neg s (e:B)))):B#B) IN ring_carrier (quadratic_ring s (p,q))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES]; ALL_TAC] THEN
  EXISTS_TAC `((ring_sub s (ring_1 s) (ring_mul s (ring_mul s (ring_sub s al
      (ring_1 s)) (e:B)) be)),(ring_mul s (ring_sub s al (ring_1 s))
      (e:B))):B#B` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`quadratic_ring s (p,q):(B#B)ring`; `((ring_sub s (ring_1
       s) (ring_mul s (ring_mul s (ring_sub s al (ring_1 s)) (e:B))
       be)),(ring_mul s (ring_sub s al (ring_1 s)) (e:B))):B#B`;
                   `((ring_sub s (ring_1 s) (ring_mul s (ring_mul s (ring_sub
                       s be (ring_1 s)) (ring_neg s (e:B))) al)),(ring_mul s
                       (ring_sub s be (ring_1 s)) (ring_neg s (e:B)))):B#B`]
                       RING_UNIT_MUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    MP_TAC(ISPECL [`quadratic_ring s (p,q):(B#B)ring`;
      `\i. ITER i (\(x,y). (th:B->B) x,th y) ((ring_sub s (ring_1 s)
          (ring_mul s (ring_mul s (ring_sub s al (ring_1 s)) (e:B))
          be)),(ring_mul s (ring_sub s al (ring_1 s)) (e:B)))`]
      RING_PRODUCT_LT_2) THEN
    REWRITE_TAC[ONE; ITER] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let RING_HOMOMORPHISM_ADIC_COMPLETION_FIELD_HOM_SING_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) w.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     prime_fibre (k,l) h v = {w} /\
     ring_isomorphism
       (completion_fibre (k,l) h v,
        fraction_ring(adic_completion_ring (ring_of_integers l) w))
       (\x. x w)
     ==> ring_homomorphism
           (fraction_ring(adic_completion_ring (ring_of_integers k) v),
            fraction_ring(adic_completion_ring (ring_of_integers l) w))
           (adic_completion_field_hom
              (ring_of_integers k,ring_of_integers l) h v w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = {ring_0(ring_of_integers (k:A ring))})` THEN
    REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) v w =
    (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x w) o
    completion_fibre_hom (k:A ring,l:B ring) h v`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; completion_fibre_hom; RESTRICTION] THEN
    SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) (h:A->B) v`
    MP_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    REWRITE_TAC[prime_fibre] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `completion_fibre (k:A ring,l:B ring) (h:A->B) v` THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_isomorphism; ring_isomorphisms]);;

let ISNORMOF_COMPLETION_FIBRE_OF_QUADRATIC_RING_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) kv (sg:B->B)
    (c:((num->A->bool)#(num->A->bool)->bool)^2^2) w lw hw th n u.
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      prime_fibre (k,l) h v = {w} /\
      kv = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
      lw = fraction_ring(adic_completion_ring (ring_of_integers l) w) /\
      hw = adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h v w /\
      ring_isomorphism (completion_fibre (k,l) h v,lw) (\x. x w) /\
      ring_automorphism lw th /\
      (!x. x IN ring_carrier(completion_fibre (k,l) h v)
           ==> sigma_tensor (k,l) h v sg x w = th(x w)) /\
      (!y. y IN ring_carrier lw
           ==> (th y = y <=> ?a. a IN ring_carrier kv /\ y = hw a)) /\
      c IN group_carrier(general_linear_group kv) /\
      ring_unit (quadratic_ring lw
        (ring_neg lw (ring_matrix_trace lw (ring_matrix_map hw c)),
         ring_neg lw (ring_matrix_det lw (ring_matrix_map hw c)))) u /\
      ring_product (quadratic_ring lw
        (ring_neg lw (ring_matrix_trace lw (ring_matrix_map hw c)),
         ring_neg lw (ring_matrix_det lw (ring_matrix_map hw c))))
        {i | i < n} (\i. ITER i (\(x,y). th x,th y) u) =
      (ring_0 lw,ring_1 lw)
      ==> ?d. d IN group_carrier
                 (general_linear_group(completion_fibre (k,l) h v)) /\
              is_norm_of (kv,completion_fibre (k,l) h v)
                (completion_fibre_hom (k,l) h v)
                (sigma_tensor (k,l) h v sg) n c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(v = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = {ring_0(ring_of_integers (k:A ring))})` THEN
    REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. completion_fibre_hom (k:A ring,l:B ring) (h:A->B) v a w =
        adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          h v w a`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) (h:A->B) v`
       MP_TAC THENL
     [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    REWRITE_TAC[completion_fibre_hom; prime_fibre; RESTRICTION] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(kv:((num->A->bool)#(num->A->bool)->bool)ring,
                      lw:((num->B->bool)#(num->B->bool)->bool)ring) hw`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_FIELD_HOM_SING_FIBRE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `g:((num->B->bool)#(num->B->bool)->bool)->
      (B->bool)->(num->B->bool)#(num->B->bool)->bool` o
   GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms])
      THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  SUBGOAL_THEN
      `ring_homomorphism(lw:((num->B->bool)#(num->B->bool)->bool)ring,lw) th`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (kv:((num->A->bool)#(num->A->bool)->bool)ring)
        ==> (g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->
            bool)#(num->B->bool)->bool)) (hw a) = completion_fibre_hom (k:A
            ring,l:B ring) (h:A->B) v a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
        `(hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)) a =
                  completion_fibre_hom (k:A ring,l:B ring) (h:A->B) v a w`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME
     `!x. x IN ring_carrier(completion_fibre (k:A ring,l:B ring) (h:A->B) v)
          ==> (g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->
              bool)#(num->B->bool)->bool)) (x w) = x`) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kv:((num->A->bool)#(num->A->bool)->bool)ring` THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) v SUBSET P} =
       {w}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `prime_fibre (k:A ring,l:B ring) (h:A->B) v = {w}` THEN
    REWRITE_TAC[prime_fibre];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (lw:((num->B->bool)#(num->B->bool)->bool)ring)
        ==> (g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->
            bool)#(num->B->bool)->bool)) (th y) =
            sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg (g y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
        `(g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->
        bool)#(num->B->bool)->bool)) y IN
                  ring_carrier(completion_fibre (k:A ring,l:B ring) (h:A->B)
                      v)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `lw:((num->B->bool)#(num->B->bool)->bool)ring` THEN
          ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg
        ((g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->
        bool)#(num->B->bool)->bool)) y) IN
                  ring_carrier(completion_fibre (k,l) h v)` ASSUME_TAC THENL
     [REWRITE_TAC[completion_fibre; PRODUCT_RING] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_SING;
                  FORALL_UNWIND_THM2] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[sigma_tensor] THEN ASM_REWRITE_TAC[prime_fibre] THEN
        REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `lw:((num->B->bool)#(num->B->bool)->bool)ring` THEN
            ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)) y =
                  sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg
                      ((g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->
                      (num->B->bool)#(num->B->bool)->bool)) y) w`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME
     `!x. x IN ring_carrier(completion_fibre (k:A ring,l:B ring) (h:A->B) v)
          ==> (g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->
              bool)#(num->B->bool)->bool)) (x w) = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (kv:((num->A->bool)#(num->A->bool)->bool)ring)
      (c:((num->A->bool)#(num->A->bool)->bool)^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
       group_carrier(general_linear_group
       (kv:((num->A->bool)#(num->A->bool)->bool)ring))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map
      (hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)) (c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                group_carrier(general_linear_group
                    (lw:((num->B->bool)#(num->B->bool)->bool)ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (lw:((num->B->bool)#(num->B->bool)->bool)ring)
      (ring_matrix_map
      (hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)) (c:((num->A->bool)#(num->A->bool)->bool)^2^2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix_map
       (hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
       bool)->bool)) (c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                 group_carrier(general_linear_group
                     (lw:((num->B->bool)#(num->B->bool)->bool)ring))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map
      (th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)) (ring_matrix_map hw
      (c:((num->A->bool)#(num->A->bool)->bool)^2^2)) =
                ring_matrix_map
                    (hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->
                    bool)#(num->B->bool)->bool))
                    (c:((num->A->bool)#(num->A->bool)->bool)^2^2)` ASSUME_TAC
                    THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `kv:((num->A->bool)#(num->A->bool)->bool)ring` THEN
        ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:((num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    MP_TAC(SPEC
        `(hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)) a` (ASSUME
     `!y. y IN ring_carrier (lw:((num->B->bool)#(num->B->bool)->bool)ring)
          ==> ((th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#
              (num->B->bool)->bool)) y = y <=>
               ?a. a IN ring_carrier
                   (kv:((num->A->bool)#(num->A->bool)->bool)ring) /\ y = hw
                   a)`)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kv:((num->A->bool)#(num->A->bool)->bool)ring` THEN
          ASM_REWRITE_TAC[];
      DISCH_THEN(fun t -> REWRITE_TAC[t]) THEN
      EXISTS_TAC `a:((num->A->bool)#(num->A->bool)->bool)` THEN
          ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lw:((num->B->bool)#(num->B->bool)->bool)ring`;
      `th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)`;
    `ring_matrix_map
        (hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)) (c:((num->A->bool)#(num->A->bool)->bool)^2^2)`;
    `ring_neg lw (ring_matrix_trace lw (ring_matrix_map
        (hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)) (c:((num->A->bool)#(num->A->bool)->bool)^2^2)))`;
    `ring_neg lw (ring_matrix_det lw (ring_matrix_map
        (hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)) (c:((num->A->bool)#(num->A->bool)->bool)^2^2)))`;
    `n:num`;
        `u:((num->B->bool)#(num->B->bool)->bool)#((num->B->bool)#(num->B->
        bool)->bool)`] QUADRATIC_RING_SIGMA_NORM_POW_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:((num->B->bool)#(num->B->bool)->bool)^2^2`
      STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B) v)
      (ring_matrix_map
          (I:((num->A->bool)#(num->A->bool)->bool)->((num->A->bool)#(num->A->
          bool)->bool)) (c:((num->A->bool)#(num->A->bool)->bool)^2^2)) =
    ring_matrix_map (completion_fibre_hom (k,l) h v) c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `kv:((num->A->bool)#(num->A->bool)->bool)ring` THEN
        ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
      [`hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)`; `kv:((num->A->bool)#(num->A->bool)->bool)ring`;
      `lw:((num->B->bool)#(num->B->bool)->bool)ring`;
      `th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)`;
    `I:((num->A->bool)#(num->A->bool)->bool)->((num->A->bool)#(num->A->
        bool)->bool)`; `completion_fibre_hom (k:A ring,l:B ring) (h:A->B) v`;
    `completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg`;
        `g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->bool)#
        (num->B->bool)->bool)`; `n:num`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `d0:((num->B->bool)#(num->B->bool)->bool)^2^2`]
    SIGMA_NORM_POW_NORM_CONJUGATE_RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [EXISTS_TAC `group_id(general_linear_group
       (lw:((num->B->bool)#(num->B->bool)->bool)ring)):((num->B->bool)#(num->
       B->bool)->bool)^2^2` THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
                    THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `p:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
      STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_map
      (g:((num->B->bool)#(num->B->bool)->bool)->((B->bool)->(num->B->bool)#
      (num->B->bool)->bool)) (d0:((num->B->bool)#(num->B->bool)->bool)^2^2)`
      THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV];
    REWRITE_TAC[is_norm_of; is_norm_conjugator] THEN
    EXISTS_TAC `p:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]]);;

let QUADRATIC_RING_SQUARE_DISCR_ITER_NORM = prove
 (`!(r:A ring) (s:B ring) (hw:A->B) (th:B->B) n t d delta.
     field r /\ field s /\ ring_homomorphism(r,s) hw /\
     ring_homomorphism(s,s) th /\ prime n /\
     (!y. y IN ring_carrier s ==> ITER n th y = y) /\
     (!y. y IN ring_carrier s
          ==> (th y = y <=> ?a. a IN ring_carrier r /\ y = hw a)) /\
     ~(ring_of_num r 2 = ring_0 r) /\
     t IN ring_carrier r /\ d IN ring_carrier r /\ ~(d = ring_0 r) /\
     ~(?a. a IN ring_carrier r /\
           ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) d) =
           ring_mul r a a) /\
     delta IN ring_carrier s /\
     ring_mul s delta delta =
     hw(ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) d))
     ==> n = 2 /\
         ?u. ring_unit (quadratic_ring s (ring_neg s (hw t),ring_neg s (hw
             d)))
               u /\
             ring_product
               (quadratic_ring s (ring_neg s (hw t),ring_neg s (hw d)))
               {i | i < n} (\i. ITER i (\(x,y). th x,th y) u) =
             (ring_0 s,ring_1 s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow r t 2 IN ring_carrier r /\
                ring_mul r (ring_of_num r 4) (d:A) IN ring_carrier r /\
                ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) d)
                    IN
                ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub s (ring_pow s ((hw:A->B) t) 2)
                  (ring_mul s (ring_of_num s 4) (hw d)) =
                hw(ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4)
                    d))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
       `ring_homomorphism(r,s) (hw:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
                     `ring_homomorphism(r,s) (hw:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
                     `ring_homomorphism(r,s) (hw:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
                     `ring_homomorphism(r,s) (hw:A->B)`); RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) (d:A))` THEN
  SUBGOAL_THEN `ring_monomorphism(r,s) (hw:A->B)` MP_TAC THENL
   [ASM_SMT_TAC[FIELD_RING_HOMOMORPHISM_IMP_MONOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun t -> rand(concl t) = `hw:A->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun t -> rand(concl t) = `th:B->B`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(hw:A->B) t IN ring_carrier s /\ hw d IN ring_carrier s /\
                hw D IN ring_carrier s /\
                (th:B->B) delta IN ring_carrier s /\ ~(hw d = ring_0 s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(d:A = ring_0 r)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (th:B->B)((hw:A->B) a) = hw a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `(hw:A->B) a` (ASSUME
     `!y. y IN ring_carrier s
          ==> ((th:B->B) y = y <=> ?a. a IN ring_carrier r /\ y = (hw:A->B)
              a)`))
    THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(delta:B = ring_0 s)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(?a. a IN ring_carrier r /\ (D:A) = ring_mul r a a)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_0 r:A` THEN
    REWRITE_TAC[RING_0; RING_MUL_LZERO] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_0] THEN
    UNDISCH_TAC `ring_mul s delta delta = (hw:A->B) D` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->B) delta = ring_neg s delta` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul s ((th:B->B) delta) (th delta) =
                  ring_mul s delta delta` MP_TAC THENL
     [MP_TAC(MP (SPECL [`delta:B`; `delta:B`] (ASSUME `!x y. x IN
         ring_carrier s /\
        y IN ring_carrier s ==> (th:B->B)(ring_mul s x y) =
        ring_mul s (th x) (th y)`)) (CONJ (ASSUME `delta IN ring_carrier (s:B
            ring)`)
        (ASSUME `delta IN ring_carrier (s:B ring)`))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ASSUME
       `!a. a IN ring_carrier r ==> (th:B->B)((hw:A->B) a) = hw a`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul s (ring_sub s ((th:B->B) delta) delta)
                    (ring_add s (th delta) delta) = ring_0 s` MP_TAC THENL
     [UNDISCH_TAC `ring_mul s ((th:B->B) delta) (th delta) =
                   ring_mul s delta delta` THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `ring_sub s ((th:B->B) delta) delta`;
                   `ring_add s ((th:B->B) delta) delta`] FIELD_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN DISCH_THEN(K ALL_TAC) THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [SUBGOAL_THEN `(th:B->B) delta = delta` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_sub s ((th:B->B) delta) delta = ring_0 s` THEN
        ASM_SIMP_TAC[RING_SUB_EQ_0];
        ALL_TAC] THEN
      UNDISCH_TAC `~(?a. a IN ring_carrier r /\ (D:A) = ring_mul r a a)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MP_TAC(MP (SPEC `delta:B` (ASSUME
       `!y. y IN ring_carrier s
            ==> ((th:B->B) y = y <=>
                 ?a. a IN ring_carrier r /\ y = (hw:A->B) a)`))
       (ASSUME `delta IN ring_carrier (s:B ring)`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
          THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
      UNDISCH_TAC `ring_mul s delta delta = (hw:A->B) D` THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC `ring_add s ((th:B->B) delta) delta = ring_0 s` THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]))];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ITER m (th:B->B) delta =
                    if EVEN m then delta else ring_neg s delta`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; EVEN] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num s 2 = ring_0 (s:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num r 2 = ring_0 (r:A ring))` THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_0; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism(r,s) (hw:A->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `EVEN n` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `delta:B` (ASSUME
      `!y. y IN ring_carrier s ==> ITER n (th:B->B) y = y`))
      (ASSUME `delta IN ring_carrier (s:B ring)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul s (ring_of_num s 2) (delta:B) = ring_0 s` MP_TAC
        THENL
     [UNDISCH_TAC `ring_neg s delta = (delta:B)` THEN W(fun (asl,w) -> let th
         = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
      ALL_TAC] THEN
    ASM_SMT_TAC[FIELD_MUL_EQ_0; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `n = 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_ODD; NOT_EVEN]; ALL_TAC] THEN
  SUBGOAL_THEN `?hf:B. hf IN ring_carrier s /\
                       ring_mul s (ring_of_num s 2) hf = ring_1 s /\ th hf =
                           hf`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_inv r (ring_of_num r 2) IN ring_carrier r /\
                  ring_mul r (ring_of_num r 2) (ring_inv r (ring_of_num r 2))
                      =
                  ring_1 (r:A ring)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM]; ALL_TAC] THEN
    EXISTS_TAC `(hw:A->B)(ring_inv r (ring_of_num r 2))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(ASSUME
       `!a. a IN ring_carrier r ==> (th:B->B)((hw:A->B) a) = hw a`) THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_of_num s 2 = (hw:A->B)(ring_of_num r 2)` SUBST1_TAC
        THENL
     [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism(r,s) (hw:A->B)`)];
      ALL_TAC] THEN
    MP_TAC(MP (SPECL [`ring_of_num r 2:A`; `ring_inv r (ring_of_num r 2):A`]
      (ASSUME `!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> (hw:A->B)(ring_mul r x y) = ring_mul s (hw x) (hw y)`))
      (CONJ (SPECL [`r:A ring`; `2`] RING_OF_NUM)
            (ASSUME `ring_inv r (ring_of_num r 2) IN ring_carrier (r:A
                ring)`)))
    THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?al be. al IN ring_carrier s /\ be IN ring_carrier s /\
            ring_mul s al be = (hw:A->B) d /\ ring_add s al be = hw t /\
            (th:B->B) al = be /\ th be = al /\ ~(al = be) /\ ~(al = ring_0 s)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_mul s (ring_add s ((hw:A->B) t) delta) hf` THEN
    EXISTS_TAC `ring_mul s (ring_sub s ((hw:A->B) t) delta) hf` THEN
    SUBGOAL_THEN `ring_add s ((hw:A->B) t) delta IN ring_carrier s /\
                  ring_sub s ((hw:A->B) t) delta IN ring_carrier s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul s (ring_mul s (ring_add s ((hw:A->B) t) delta) hf)
                 (ring_mul s (ring_sub s (hw t) delta) hf) = hw d`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_mul s delta delta =
                    ring_sub s (ring_mul s ((hw:A->B) t) (hw t))
                      (ring_mul s (ring_of_num s 4) (hw d))` MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM RING_POW_2] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `ring_mul s (ring_of_num s 2) hf = ring_1 (s:B ring)` THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_mul s (ring_of_num s 2) hf = ring_1 (s:B ring)` THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[RING_NEG; RING_NEG_NEG];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(delta:B = ring_0 s)` THEN
      REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_mul s (ring_of_num s 2) hf = ring_1 (s:B ring)`;
        `ring_mul s (ring_add s ((hw:A->B) t) delta) hf =
         ring_mul s (ring_sub s (hw t) delta) hf`] THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
      DISCH_TAC THEN
      UNDISCH_TAC `~((hw:A->B) d = ring_0 s)` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun t -> rand(concl t) =
          `(hw:A->B) d`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `th:B->B`; `ring_neg s ((hw:A->B) t)`;
    `ring_neg s ((hw:A->B) d)`; `al:B`; `be:B`]
    QUADRATIC_RING_SPLIT_ITER_NORM_2) THEN
  ASM_REWRITE_TAC[]);;

(* Non-square discriminants: evaluation, compositum, local norms. *)
let QUADRATIC_RING_EVAL0_HOM = prove
 (`!(s:B ring) p q w.
        p IN ring_carrier s /\ q IN ring_carrier s /\ w IN ring_carrier s /\
        ring_add s (ring_pow s w 2) (ring_mul s p w) = q
        ==> ring_homomorphism(quadratic_ring s (p,q),s)
                             (\(a,b). ring_add s a (ring_mul s b w))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM]
      THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

let QUADRATIC_RING_EVAL_HOM = prove
 (`!(r:A ring) (s:B ring) h p q w.
        ring_homomorphism(r,s) h /\
        p IN ring_carrier r /\ q IN ring_carrier r /\ w IN ring_carrier s /\
        ring_add s (ring_pow s w 2) (ring_mul s (h p) w) = h q
        ==> ring_homomorphism(quadratic_ring r (p,q),s)
                             (\(u,v). ring_add s (h u) (ring_mul s (h v) w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w)) =
    (\(a,b). ring_add s a (ring_mul s b w)) o (\(u,v). h u,h v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `quadratic_ring (s:B ring) ((h:A->B) p,h q)` THEN
  ASM_SIMP_TAC[QUADRATIC_RING_HOMOMORPHISM_MAP] THEN
  MATCH_MP_TAC QUADRATIC_RING_EVAL0_HOM THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let QUADRATIC_RING_TENSOR_LIFT_NORM = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) p q ph th n e.
     ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
     p IN ring_carrier r /\ q IN ring_carrier r /\
     ring_isomorphism(quadratic_ring r (p,q),s) ph /\
     (!a. a IN ring_carrier r ==> ph(a,ring_0 r) = h a) /\
     ring_automorphism t th /\
     (!a. a IN ring_carrier r ==> th(k a) = k a) /\
     ring_unit (tensor_ring (r,s,t) (h,k)) e /\
     ring_product (tensor_ring (r,s,t) (h,k)) {i | i < n}
       (\i. ITER i (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)) e) =
     tensor_ring_inl (r,s,t) (h,k) (ph(ring_0 r,ring_1 r))
     ==> ?u. ring_unit (quadratic_ring t (k p,k q)) u /\
             ring_product (quadratic_ring t (k p,k q)) {i | i < n}
               (\i. ITER i (\(x,y). th x,th y) u) =
             (ring_0 t,ring_1 t)`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:B->A#A` o GEN_REWRITE_RULE I
      [ring_isomorphism]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]))
      THEN
  (SUBGOAL_THEN `ring_homomorphism(t:C ring,t) th` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(k:A->C) p IN ring_carrier t /\ k q IN ring_carrier t /\
                (th:C->C) (k p) = k p /\ th (k q) = k q /\
                (!y. y IN ring_carrier t ==> th y IN ring_carrier t)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_homomorphism(quadratic_ring t ((k:A->C) p,k q),
                  quadratic_ring t (k p,k q)) (\(x,y). (th:C->C) x,th y) /\
                ring_homomorphism(quadratic_ring r (p,q),
                  quadratic_ring t ((k:A->C) p,k q)) (\(x,y). k x,k y) /\
                ring_homomorphism(t,quadratic_ring t ((k:A->C) p,k q))
                  (\y. y,ring_0 t)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`t:C ring`; `t:C ring`; `th:C->C`; `(k:A->C) p`;
                     `(k:A->C) q`] QUADRATIC_RING_HOMOMORPHISM_MAP) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC QUADRATIC_RING_HOMOMORPHISM_MAP THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC]) THEN
  (ABBREV_TAC `Psi = tensor_ring_lift (r,s,t,quadratic_ring t ((k:A->C) p,k
      q))
     (h:A->B,k,\a:A. k a,ring_0 t)
     ((\(x,y). (k:A->C) x,k y) o (g:B->A#A),\y:C. y,ring_0 t)`) THEN
  (MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
    `quadratic_ring t ((k:A->C) p,k q)`; `h:A->B`; `k:A->C`;
    `\a:A. (k:A->C) a,ring_0 (t:C ring)`;
    `(\(x,y). (k:A->C) x,k y) o (g:B->A#A)`; `\y:C. y,ring_0 (t:C ring)`]
        TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; o_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quadratic_ring r (p:A,q)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:B->A#A)((h:A->B) a) = a,ring_0 r` SUBST1_TAC THENL
       [ASM_SMT_TAC[QUADRATIC_RING_CLAUSES; RING_0]; ALL_TAC] THEN
      REWRITE_TAC[PAIR_EQ] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  REWRITE_TAC[algebra_homomorphism; o_THM] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s:B ring`; `t:C ring`;
    `h:A->B`; `k:A->C`; `h:A->B`; `k:A->C`; `I:B->B`; `th:C->C`]
    TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_I; I_THM] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,t) (h:A->B,k:A->C))
        ==> (Psi:((B#C->A)->bool)->C#C)
              (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th) z) =
            (\(x,y). (th:C->C) x,th y) (Psi z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
      `quadratic_ring t ((k:A->C) p,k q)`; `h:A->B`; `k:A->C`;
      `(Psi:((B#C->A)->bool)->C#C) o
       tensor_ring_map (r,s,t,s,t) (h:A->B,k:A->C,h,k) (I,th)`;
      `(\(x,y). (th:C->C) x,th y) o (Psi:((B#C->A)->bool)->C#C)`]
      RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quadratic_ring t ((k:A->C) p,k q)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM] THEN
      SUBGOAL_THEN `(g:B->A#A) x IN ring_carrier(quadratic_ring r (p,q))`
      MP_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SPEC_TAC(`(g:B->A#A) x`,`z:A#A`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ];
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[PAIR_EQ] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!i z. z IN ring_carrier(tensor_ring (r,s,t) (h:A->B,k:A->C))
          ==> ITER i (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)) z IN
                ring_carrier(tensor_ring (r,s,t) (h,k)) /\
              (Psi:((B#C->A)->bool)->C#C)
                (ITER i (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)) z) =
              ITER i (\(x,y). (th:C->C) x,th y) (Psi z)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:(B#C->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST [ASM_SIMP_TAC[] THEN NO_TAC;
           ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC]) THEN
  (EXISTS_TAC `(Psi:((B#C->A)->bool)->C#C) e` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_product (quadratic_ring t ((k:A->C) p,k q)) {i | i < n}
      (\i. ITER i (\(x,y). (th:C->C) x,th y)
             ((Psi:((B#C->A)->bool)->C#C) e)) =
    ring_product (quadratic_ring t ((k:A->C) p,k q)) {i | i < n}
      (Psi o (\i. ITER i
         (tensor_ring_map (r,s,t,s,t) (h:A->B,k,h,k) (I,th)) e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`tensor_ring (r,s,t) (h:A->B,k:A->C)`;
    `quadratic_ring t ((k:A->C) p,k q)`; `Psi:((B#C->A)->bool)->C#C`;
    `\i. ITER i (tensor_ring_map (r,s,t,s,t) (h:A->B,k:A->C,h,k) (I,th)) e`;
    `{i:num | i < n}`]
    (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] RING_HOMOMORPHISM_PRODUCT))
        THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]) THEN
  (SUBGOAL_THEN
   `(ring_0 r,ring_1 r) IN ring_carrier(quadratic_ring r (p:A,q)) /\
    (ph:A#A->B)(ring_0 r,ring_1 r) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0; RING_1] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; QUADRATIC_RING_CLAUSES;
                  RING_0; RING_1];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[o_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `k:A->C`] RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `k:A->C`] RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[PAIR_EQ]));;

let QUADRATIC_RING_EVAL_ISOMORPHISM = prove
 (`!(r:A ring) (s:B ring) h p q w.
     field r /\ field s /\ ring_homomorphism(r,s) h /\
     p IN ring_carrier r /\ q IN ring_carrier r /\
     ~(?a. a IN ring_carrier r /\
           ring_add r (ring_pow r p 2) (ring_mul r (ring_of_num r 4) q) =
           ring_mul r a a) /\
     w IN ring_carrier s /\
     ring_add s (ring_pow s w 2) (ring_mul s (h p) w) = h q /\
     extension_degree(r,s) h = 2
     ==> ring_isomorphism(quadratic_ring r (p,q),s)
           (\(u,v). ring_add s (h u) (ring_mul s (h v) w))`,
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(quadratic_ring (r:A ring) (p,q))` ASSUME_TAC THENL
   [MATCH_MP_TAC QUADRATIC_RING_FIELD_DISCRIMINANT THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_homomorphism(quadratic_ring (r:A ring) (p,q),s)
       (\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w))` ASSUME_TAC
           THENL
   [MATCH_MP_TAC QUADRATIC_RING_EVAL_HOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(quadratic_ring (r:A ring) (p,q),s)
       (\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w))` ASSUME_TAC
           THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_IMP_MONOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_monomorphism(r:A ring,quadratic_ring r (p,q))
                  (\x. x,ring_0 r)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree(r:A ring,quadratic_ring r (p,q))
                  (\x. x,ring_0 r) = 2` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `\i. if i = 0 then (ring_1 r,ring_0 r)
                    else (ring_0 r,ring_1 (r:A ring))` THEN
    ASM_SIMP_TAC[QUADRATIC_RING_FREE_BASIS;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`\x:A. x,ring_0 (r:A ring)`;
    `\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w)`; `r:A ring`;
    `quadratic_ring (r:A ring) (p,q)`; `s:B ring`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  SUBGOAL_THEN
   `extension_degree (r,s)
      ((\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w)) o
       (\x:A. x,ring_0 r)) = extension_degree (r,s) h`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `extension_degree(quadratic_ring (r:A ring) (p,q),s)
     (\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w)) = 1`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w)`;
    `quadratic_ring (r:A ring) (p,q)`; `s:B ring`] EXTENSION_DEGREE_EQ_1) THEN
  ASM_REWRITE_TAC[field_extension] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_ISOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism] o check
   (fun th -> fst(strip_comb(concl th)) = `ring_monomorphism:
      ((A#A)ring#B ring)->(A#A->B)->bool`)) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2)));;

let QUADRATIC_RING_NUMBER_FIELD = prove
 (`!(k:A ring) d.
     number_field k /\ d IN ring_carrier k /\
     ~(?y. y IN ring_carrier k /\ ring_pow k y 2 = d)
     ==> number_field(quadratic_ring k (ring_0 k,d)) /\
         ring_monomorphism(k,quadratic_ring k (ring_0 k,d)) (\x. x,ring_0 k)
             /\
         extension_degree(k,quadratic_ring k (ring_0 k,d)) (\x. x,ring_0 k) =
         2`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,quadratic_ring k (ring_0 k,d))
                  (\x. x,ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING; RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quadratic_ring (k:A ring) (ring_0 k,d))` ASSUME_TAC
      THENL
   [MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_ADD_RZERO; RING_POW] THEN
    ASM_MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `extension_degree(k:A ring,quadratic_ring k (ring_0 k,d))
                  (\x. x,ring_0 k) = 2` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `\i. if i = 0 then (ring_1 k,ring_0 k)
                    else (ring_0 k,ring_1 (k:A ring))` THEN
    ASM_SIMP_TAC[QUADRATIC_RING_FREE_BASIS;
        RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_0];
    ALL_TAC]) THEN
  (ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
  EXISTS_TAC `k:A ring` THEN EXISTS_TAC `\x:A. x,ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\x:A. x,ring_0 (k:A ring)`; `k:A ring`;
                 `quadratic_ring (k:A ring) (ring_0 k,d)`]
    EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[field_extension; ARITH_EQ]));;

let QUADRATIC_RING_SQRT_DISCR_NORM_ISOMORPHISM = prove
 (`!(r:A ring) (s:B ring) h t d s0.
     field r /\ field s /\ ring_homomorphism(r,s) h /\
     extension_degree(r,s) h = 2 /\
     t IN ring_carrier r /\ d IN ring_carrier r /\ ~(d = ring_0 r) /\
     ~(ring_of_num r 2 = ring_0 r) /\
     ~(?a. a IN ring_carrier r /\
           ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) d) =
           ring_mul r a a) /\
     s0 IN ring_carrier s /\
     ring_mul s s0 s0 =
     h(ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) d))
     ==> ?ph. ring_isomorphism
                (quadratic_ring r (ring_neg r t,ring_neg r d),s) ph /\
              (!a. a IN ring_carrier r ==> ph(a,ring_0 r) = h a) /\
              ph(ring_0 r,ring_1 r) IN ring_carrier s /\
              ~(ph(ring_0 r,ring_1 r) = ring_0 s) /\
              algebra_norm(r,s) h (ph(ring_0 r,ring_1 r)) = d`,
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(r:A ring,s:B ring) h` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_IMP_MONOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_NEG) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC) THEN
  (SUBGOAL_THEN `(h:A->B) t IN ring_carrier s /\ h d IN ring_carrier s /\
                ~(h d = ring_0 s) /\ ~(ring_of_num s 2 = ring_0 s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_0; RING_OF_NUM];
    ALL_TAC]) THEN
  (ABBREV_TAC `X = ring_mul s (ring_inv s (ring_of_num s 2))
                    (ring_add s ((h:A->B) t) s0)` THEN
  SUBGOAL_THEN `ring_inv s (ring_of_num s 2) IN ring_carrier (s:B ring) /\
                ring_mul s (ring_of_num s 2) (ring_inv s (ring_of_num s 2)) =
                ring_1 s /\ (X:B) IN ring_carrier s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM; RING_MUL; RING_ADD];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_add s (ring_pow s (X:B) 2)
                  (ring_mul s ((h:A->B)(ring_neg r t)) X) = h(ring_neg r d)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM; RING_SUB] THEN
    UNDISCH_TAC `ring_mul s s0 s0 =
       (h:A->B)(ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4)
           d))` THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM; RING_SUB] THEN
    UNDISCH_TAC `ring_mul s (ring_of_num s 2) (ring_inv s (ring_of_num s 2)) =
                 ring_1 (s:B ring)` THEN
    EXPAND_TAC "X" THEN
    W(fun (asl,w) -> let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `ring_neg r (t:A)`;
    `ring_neg r (d:A)`; `X:B`] QUADRATIC_RING_EVAL_ISOMORPHISM) THEN
  ASM_SIMP_TAC[RING_NEG] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `ring_add r (ring_pow r (ring_neg r t) 2)
        (ring_mul r (ring_of_num r 4) (ring_neg r d)) =
      ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) (d:A))`
    (fun th -> ASM_REWRITE_TAC[th]) THEN RING_TAC;
    DISCH_TAC]) THEN
  (EXISTS_TAC `\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) X)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_add s (ring_0 s) (ring_mul s (ring_1 s) X) = (X:B)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_LZERO; RING_MUL; RING_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_add s (ring_pow s (ring_0 s) 2)
                   (ring_mul s ((h:A->B)(ring_neg r t)) (ring_0 s)) =
                 h(ring_neg r d)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_0;
                 RING_NEG; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[RING_NEG_EQ_0];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `algebra_norm (r,s) (h:A->B) X =
    algebra_norm (r,quadratic_ring r (ring_neg r t,ring_neg r d))
      (\x:A. x,ring_0 r) (ring_0 r,ring_1 r)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
      `quadratic_ring r (ring_neg r t,ring_neg r (d:A))`; `s:B ring`;
      `\x:A. x,ring_0 (r:A ring)`; `h:A->B`;
      `\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) X)`; `2`;
      `\i. if i = 0 then (ring_1 r,ring_0 r) else (ring_0 r,ring_1 (r:A
          ring))`;
      `(ring_0 r,ring_1 r):A#A`] ALGEBRA_NORM_RING_ISOMORPHISM) THEN
    ASM_SIMP_TAC[QUADRATIC_RING_FREE_BASIS; RING_NEG;
      RING_MONOMORPHISM_QUADRATIC_RING; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      QUADRATIC_RING_CLAUSES; RING_0; RING_1] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_LZERO];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[GSYM QUADRATIC_NORM_ALGEBRA_NORM; RING_NEG;
               QUADRATIC_RING_CLAUSES; RING_0; RING_1] THEN
  REWRITE_TAC[quadratic_norm] THEN RING_TAC));;

let SUBRING_GENERATED_ADD_MUL = prove
 (`!r s:A->bool. ring_add (subring_generated r s) = ring_add r /\
                 ring_mul (subring_generated r s) = ring_mul r`,
  REWRITE_TAC[SUBRING_GENERATED]);;

let QUADRATIC_RING_BASECHANGE_COMPOSITUM = prove
 (`!(k:A ring) (l:B ring) hl d.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) hl /\
     d IN ring_carrier k /\
     ~(?y. y IN ring_carrier k /\ ring_pow k y 2 = d) /\
     ~(?y. y IN ring_carrier l /\ ring_pow l y 2 = hl d)
     ==> number_field(quadratic_ring k (ring_0 k,d)) /\
         number_field(quadratic_ring l (ring_0 l,hl d)) /\
         ring_homomorphism(k,quadratic_ring k (ring_0 k,d)) (\x. x,ring_0 k)
             /\
         extension_degree(k,quadratic_ring k (ring_0 k,d)) (\x. x,ring_0 k) =
         2 /\
         ring_homomorphism(l,quadratic_ring l (ring_0 l,hl d))
           (\x. x,ring_0 l) /\
         ring_homomorphism(quadratic_ring k (ring_0 k,d),
                           quadratic_ring l (ring_0 l,hl d))
           (\(x,y). hl x,hl y) /\
         extension_degree(quadratic_ring k (ring_0 k,d),
                          quadratic_ring l (ring_0 l,hl d))
           (\(x,y). hl x,hl y) = extension_degree(k,l) hl /\
         ring_carrier(subring_generated (quadratic_ring l (ring_0 l,hl d))
           (IMAGE (\(x,y). hl x,hl y)
              (ring_carrier(quadratic_ring k (ring_0 k,d))) UNION
            IMAGE (\x. x,ring_0 l) (ring_carrier l))) =
         ring_carrier(quadratic_ring l (ring_0 l,hl d)) /\
         (ring_0 k,ring_1 k) IN ring_carrier(quadratic_ring k (ring_0 k,d)) /\
         ring_pow (quadratic_ring k (ring_0 k,d)) (ring_0 k,ring_1 k) 2 =
         (d,ring_0 k)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] QUADRATIC_RING_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`l:B ring`; `(hl:A->B) d`] QUADRATIC_RING_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN
  SUBGOAL_THEN `(hl:A->B) d IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  MAP_EVERY (ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD)
   [ASSUME `number_field(k:A ring)`; ASSUME `number_field(l:B ring)`;
    ASSUME `number_field(quadratic_ring (k:A ring) (ring_0 k,d))`;
    ASSUME `number_field(quadratic_ring (l:B ring) (ring_0 l,hl(d:A)))`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`] RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`] RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC) THEN
  (SUBGOAL_THEN `ring_homomorphism(quadratic_ring k (ring_0 k,d),
                  quadratic_ring l (ring_0 l,(hl:A->B) d)) (\(x,y). hl x,hl
                      y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `ring_0 (k:A ring)`;
                   `d:A`] QUADRATIC_RING_HOMOMORPHISM_MAP) THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(ring_0 k,ring_1 k) IN
                ring_carrier(quadratic_ring k (ring_0 k,d:A))` ASSUME_TAC
                    THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0; RING_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_pow (quadratic_ring k (ring_0 k,d)) (ring_0 k,ring_1 k)
      2 =
                (d:A,ring_0 k)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_POW_2; QUADRATIC_RING_CLAUSES; RING_0; RING_1] THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_carrier(subring_generated (quadratic_ring (l:B ring) (ring_0
       l,(hl:A->B) d))
     (IMAGE (\(x,y). (hl:A->B) x,hl y) (ring_carrier(quadratic_ring (k:A
         ring) (ring_0 k,d))) UNION
      IMAGE (\x:B. x,ring_0 l) (ring_carrier l))) =
          ring_carrier(quadratic_ring (l:B ring) (ring_0 l,(hl:A->B) d))`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:B,b) = ring_add (quadratic_ring (l:B ring) (ring_0 l,(hl:A->B) d))
         (a,ring_0 l)
                  (ring_mul (quadratic_ring (l:B ring) (ring_0 l,(hl:A->B)
                      d)) (b,ring_0 l) (ring_0 l,ring_1 l))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QUADRATIC_RING_DECOMPOSE THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(a:B,ring_0 l) IN ring_carrier(subring_generated (quadratic_ring (l:B
         ring) (ring_0 l,(hl:A->B) d))
     (IMAGE (\(x,y). (hl:A->B) x,hl y) (ring_carrier(quadratic_ring (k:A
         ring) (ring_0 k,d))) UNION
      IMAGE (\x:B. x,ring_0 l) (ring_carrier l))) /\
      (b:B,ring_0 l) IN ring_carrier(subring_generated (quadratic_ring (l:B
          ring) (ring_0 l,(hl:A->B) d))
     (IMAGE (\(x,y). (hl:A->B) x,hl y) (ring_carrier(quadratic_ring (k:A
         ring) (ring_0 k,d))) UNION
      IMAGE (\x:B. x,ring_0 l) (ring_carrier l))) /\
      (ring_0 l,ring_1 l) IN ring_carrier(subring_generated (quadratic_ring
          (l:B ring) (ring_0 l,(hl:A->B) d))
     (IMAGE (\(x,y). (hl:A->B) x,hl y) (ring_carrier(quadratic_ring (k:A
         ring) (ring_0 k,d))) UNION
      IMAGE (\x:B. x,ring_0 l) (ring_carrier l)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0; RING_1; IN_UNION; IN_IMAGE;
                   EXISTS_PAIR_THM; PAIR_EQ] THEN
      ASM_SMT_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated (quadratic_ring (l:B ring) (ring_0
        l,(hl:A->B) d))
     (IMAGE (\(x,y). (hl:A->B) x,hl y) (ring_carrier(quadratic_ring (k:A
         ring) (ring_0 k,d))) UNION
      IMAGE (\x:B. x,ring_0 l) (ring_carrier l))`; `(b:B,ring_0 (l:B ring))`;
          `(ring_0 l,ring_1 (l:B ring))`]
      RING_MUL) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_ADD_MUL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated (quadratic_ring (l:B ring) (ring_0
        l,(hl:A->B) d))
     (IMAGE (\(x,y). (hl:A->B) x,hl y) (ring_carrier(quadratic_ring (k:A
         ring) (ring_0 k,d))) UNION
      IMAGE (\x:B. x,ring_0 l) (ring_carrier l))`; `(a:B,ring_0 (l:B ring))`;
      `ring_mul (quadratic_ring (l:B ring) (ring_0 l,(hl:A->B) d)) (b,ring_0
          l) (ring_0 l,ring_1 l)`] RING_ADD) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_ADD_MUL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_monomorphism(k:A ring,l) hl /\
                ring_monomorphism(quadratic_ring (k:A ring) (ring_0
                    k,d:A),quadratic_ring (l:B ring) (ring_0 l,(hl:A->B) d))
                    (\(x,y). hl x,hl y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_IMP_MONOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hl:A->B`; `\x:B. x,ring_0 (l:B ring)`; `k:A ring`;
                 `l:B ring`; `quadratic_ring (l:B ring) (ring_0 l,(hl:A->B)
                     d)`] EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL [`\x:A. x,ring_0 (k:A ring)`; `\(x,y). (hl:A->B) x,hl y`;
                 `k:A ring`; `quadratic_ring (k:A ring) (ring_0 k,d:A)`;
                     `quadratic_ring (l:B ring) (ring_0 l,(hl:A->B) d)`]
                     EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  SUBGOAL_THEN
   `extension_degree (k,quadratic_ring (l:B ring) (ring_0 l,(hl:A->B) d))
       ((\(x,y). (hl:A->B) x,hl y) o (\x:A. x,ring_0 k)) =
    extension_degree (k,quadratic_ring (l:B ring) (ring_0 l,(hl:A->B) d))
        ((\x:B. x,ring_0 l) o hl)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B#B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  ARITH_TAC));;

let RING_SQUARE_CLASS_SCALE = prove
 (`!(r:A ring) D c c0 i.
     D IN ring_carrier r /\ c IN ring_carrier r /\ c0 IN ring_carrier r /\
     i IN ring_carrier r /\ ring_mul r c0 i = ring_1 r /\
     ring_pow r c 2 = ring_mul r D (ring_pow r c0 2)
     ==> D = ring_mul r (ring_mul r c i) (ring_mul r c i)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN UNDISCH_TAC `ring_mul r c0 i = ring_1 (r:A ring)` THEN
  UNDISCH_TAC `ring_pow r c 2 = ring_mul r D (ring_pow r (c0:A) 2)` THEN
  RING_TAC);;

let QUADRATIC_RING_NONSQUARE_DISCR_COMPLETION_NORM = prove
 (`!(k:A ring) (l:B ring) h v w sg ov kv ordv th t dd.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     (!P. P IN prime_fibre (k,l) h v
          ==> ramification_index (ring_of_integers k,ring_of_integers l)
                h P = 1) /\
     ov = adic_completion_ring (ring_of_integers k) v /\
     kv = fraction_ring ov /\
     ordv = dedekind_valuation (ov,kv)
              (ring_fractionate ov {a | ring_regular ov a})
              (ideal_generated ov
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v))
                     /\
     prime_fibre (k,l) h v = {w} /\
     ring_automorphism (fraction_ring(adic_completion_ring (ring_of_integers
         (l:B ring)) w)) th /\
     (!y. y IN ring_carrier l
          ==> th(finite_adele_map (ring_of_integers l,l) I y w) =
              finite_adele_map (ring_of_integers l,l) I (sg y) w) /\
     (!y. y IN ring_carrier (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) w))
          ==> ITER (extension_degree(k,l) h) th y = y) /\
     ~(!y. y IN ring_carrier (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) w)) ==> th y = y) /\
     (!y. y IN ring_carrier (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) w))
          ==> (th y = y <=> ?a. a IN ring_carrier kv /\ y =
              (adic_completion_field_hom (ring_of_integers (k:A
              ring),ring_of_integers (l:B ring)) h v w) a)) /\
     extension_degree(kv,(fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) w))) ((adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v w)) =
         extension_degree(k,l) h /\
     t IN ring_carrier kv /\ dd IN ring_carrier kv /\ ~(dd = ring_0 kv) /\
     ~(?a. a IN ring_carrier kv /\ ring_sub kv (ring_pow kv t 2) (ring_mul kv
         (ring_of_num kv 4) dd) = ring_mul kv a a) /\
     &(extension_degree(k,l) h) divides ordv dd /\
     ~(?delta. delta IN ring_carrier (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) w)) /\
               ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
                   (l:B ring)) w)) delta delta = (adic_completion_field_hom
                   (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                   h v w) (ring_sub kv (ring_pow kv t 2) (ring_mul kv
                   (ring_of_num kv 4) dd)))
     ==> ?u. ring_unit (quadratic_ring (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) w))
                (ring_neg (fraction_ring(adic_completion_ring
                    (ring_of_integers (l:B ring)) w))
                    ((adic_completion_field_hom (ring_of_integers (k:A
                    ring),ring_of_integers (l:B ring)) h v w) t),ring_neg
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (l:B ring)) w)) ((adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    h v w) dd))) u /\
             ring_product (quadratic_ring (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) w))
                (ring_neg (fraction_ring(adic_completion_ring
                    (ring_of_integers (l:B ring)) w))
                    ((adic_completion_field_hom (ring_of_integers (k:A
                    ring),ring_of_integers (l:B ring)) h v w) t),ring_neg
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (l:B ring)) w)) ((adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    h v w) dd)))
               {i | i < extension_degree(k,l) h}
               (\i. ITER i (\(x,y). th x,th y) u) =
             (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
                 (l:B ring)) w)),ring_1 (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) w)))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> let l = lhand(concl th) in
    is_var l && fst(dest_var l) = "kv")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> let l = lhand(concl th) in
    is_var l && fst(dest_var l) = "ov")) THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers l) (w:B->bool) /\
                IMAGE (h:A->B) v SUBSET w` STRIP_ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(w:B->bool) IN {w}`) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]
      THEN ASSUME_TAC th) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = {ring_0(ring_of_integers (k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
    FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `I:B->B`; `w:B->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) THEN
  (SUBGOAL_THEN `ring_sub (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) v)) (ring_pow
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)) t
      2) (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) v)) (ring_of_num (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) v)) 4) dd)
                  IN ring_carrier (fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) v)) /\
                ~(ring_sub (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) v)) (ring_pow
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) t 2)
                   (ring_mul (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) v)) (ring_of_num
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) v)) 4) dd) = ring_0
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) v)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM];
      DISCH_TAC THEN
      UNDISCH_TAC `~(?a. a IN ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          v)) /\
         ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
             ring)) v)) (ring_pow (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) v)) t 2) (ring_mul
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A
             ring)) v)) (ring_of_num (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) v)) 4) dd) =
         ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (k:A
             ring)) v)) a a)` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          v))` THEN
      SIMP_TAC[RING_0; RING_MUL_LZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`;
      `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))`;
    `ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) v)) (ring_pow (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) t 2) (ring_mul
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        (ring_of_num (fraction_ring(adic_completion_ring (ring_of_integers
        (k:A ring)) v)) 4) dd)`]
    NUMBER_FIELD_ADIC_COMPLETION_SQUARE_CLASS_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:A` (X_CHOOSE_THEN
    `c0:(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC))) THEN
  (SUBGOAL_THEN `~(?c. c IN ring_carrier (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) v)) /\ ring_pow
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)) c
      2 =
                 finite_adele_map (ring_of_integers k,k) I (d0:A) v)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(?a. a IN ring_carrier (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) /\ ring_sub
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) v)) t 2) (ring_mul (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) (ring_of_num
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        4) dd) = ring_mul (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) a a)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_mul
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        c (ring_inv (fraction_ring(adic_completion_ring (ring_of_integers
        (k:A ring)) v)) c0)` THEN
    SUBGOAL_THEN `ring_inv (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) c0 IN ring_carrier
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        /\
                  ring_mul (fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) v)) c0 (ring_inv
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) c0) = ring_1
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC]
        THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SQUARE_CLASS_SCALE THEN
      EXISTS_TAC `c0:(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~(?y. y IN ring_carrier k /\ ring_pow k y 2 = (d0:A))`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(?c. c IN ring_carrier (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) /\ ring_pow
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        c 2 =
                   finite_adele_map (ring_of_integers k,k) I (d0:A) v)` THEN
    REWRITE_TAC[] THEN
    EXISTS_TAC `finite_adele_map (ring_of_integers k,k) I (y:A) v` THEN
    MP_TAC(ISPECL [`k:A ring`; `(fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v))`;
      `\a:A. finite_adele_map (ring_of_integers k,k) I a v`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `(fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v))`;
      `\a:A. finite_adele_map (ring_of_integers k,k) I a v`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`y:A`; `2`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_homomorphism((fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) v)),(fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) w))) ((adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v w)) /\
    (!x y. x IN ring_carrier (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) /\ y IN ring_carrier
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        /\
           (adic_completion_field_hom (ring_of_integers (k:A
               ring),ring_of_integers (l:B ring)) h v w) x =
               (adic_completion_field_hom (ring_of_integers (k:A
               ring),ring_of_integers (l:B ring)) h v w) y ==> x = y)`
               STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) h v w) c0 IN ring_carrier
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w))
      /\ ~((adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) h v w) c0 = ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w)))
      /\
                (adic_completion_field_hom (ring_of_integers (k:A
                    ring),ring_of_integers (l:B ring)) h v w) (ring_sub
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) (ring_pow
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) t 2) (ring_mul
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) (ring_of_num
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) 4) dd)) IN ring_carrier
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (l:B ring)) w))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0; RING_0];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~(?y. y IN ring_carrier l /\ ring_pow l y 2 = (h:A->B) d0)`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `(fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) w))`;
      `\a:B. finite_adele_map (ring_of_integers l,l) I a w`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`l:B ring`; `(fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) w))`;
      `\a:B. finite_adele_map (ring_of_integers l,l) I a w`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `2`]) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `finite_adele_map (ring_of_integers l,l) I ((h:A->B) d0) w =
                  ring_mul (fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) w))
                      ((adic_completion_field_hom (ring_of_integers (k:A
                      ring),ring_of_integers (l:B ring)) h v w) (ring_sub
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) (ring_pow
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) t 2) (ring_mul
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) (ring_of_num
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) 4) dd))) (ring_pow
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (l:B ring)) w)) ((adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers (l:B
                      ring)) h v w) c0) 2)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `finite_adele_map (ring_of_integers l,l) I ((h:A->B) d0) w
         =
                    (adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) h v w)
                        (finite_adele_map (ring_of_integers k,k) I d0 v)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) v))`; `(fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) w))`; `(adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v w)`]
          RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) v))`; `(fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) w))`; `(adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v w)`]
          RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(?delta. delta IN ring_carrier
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w))
        /\
               ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
                   (l:B ring)) w)) delta delta = (adic_completion_field_hom
                   (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                   h v w) (ring_sub (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) v)) (ring_pow
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) v)) t 2) (ring_mul
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) v)) (ring_of_num
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) v)) 4) dd)))` THEN
    REWRITE_TAC[] THEN
    EXISTS_TAC `ring_mul (fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) w)) (finite_adele_map (ring_of_integers
        l,l) I (y:B) w)
                  (ring_inv (fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) w))
                      ((adic_completion_field_hom (ring_of_integers (k:A
                      ring),ring_of_integers (l:B ring)) h v w) c0))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SQUARE_CLASS_SCALE THEN
    EXISTS_TAC `(adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) h v w) c0` THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d0:A`]
    QUADRATIC_RING_BASECHANGE_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`k:A ring`; `(quadratic_ring (k:A ring) (ring_0 k,d0:A))`;
      `\x:A. x,ring_0 (k:A ring)`; `v:A->bool`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))`;
        `d0:A`; `(ring_0 k,ring_1 k):A#A`]
    QUADRATIC_UNIQUE_PRIME_NONSQUARE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vv:(A#A)->bool` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `prime_ideal (ring_of_integers (quadratic_ring (k:A ring)
      (ring_0 k,d0:A))) (vv:(A#A)->bool) /\
                IMAGE (\x:A. x,ring_0 k) v SUBSET vv` STRIP_ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(vv:(A#A)->bool) IN {vv}`) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]
      THEN ASSUME_TAC th) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(quadratic_ring (k:A ring) (ring_0 k,d0:A))`;
      `\x:A. x,ring_0 (k:A ring)`; `v:A->bool`;
                 `vv:(A#A)->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION)
                     THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(quadratic_ring (k:A ring) (ring_0 k,d0:A))`;
      `vv:(A#A)->bool`]
    FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(quadratic_ring (k:A ring) (ring_0 k,d0:A))`;
      `(quadratic_ring (k:A ring) (ring_0 k,d0:A))`; `I:A#A->A#A`;
      `vv:(A#A)->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) THEN
  (SUBGOAL_THEN `ring_homomorphism((fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) v)),(fraction_ring(adic_completion_ring
      (ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv)))
      ((adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
      (\x:A. x,ring_0 k) v vv)) /\
    (!x y. x IN ring_carrier (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) /\ y IN ring_carrier
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
        /\
           (adic_completion_field_hom (ring_of_integers (k:A
               ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0
               k,d0:A))) (\x:A. x,ring_0 k) v vv) x =
               (adic_completion_field_hom (ring_of_integers (k:A
               ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0
               k,d0:A))) (\x:A. x,ring_0 k) v vv) y ==> x = y)`
               STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
      (\x:A. x,ring_0 k) v vv) c0 IN ring_carrier
      (fraction_ring(adic_completion_ring (ring_of_integers (quadratic_ring
      (k:A ring) (ring_0 k,d0:A))) vv)) /\ ~((adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (quadratic_ring (k:A
      ring) (ring_0 k,d0:A))) (\x:A. x,ring_0 k) v vv) c0 = ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (quadratic_ring
      (k:A ring) (ring_0 k,d0:A))) vv))) /\
                (adic_completion_field_hom (ring_of_integers (k:A
                    ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0
                    k,d0:A))) (\x:A. x,ring_0 k) v vv) (ring_sub
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) (ring_pow
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) t 2) (ring_mul
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) (ring_of_num
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) 4) dd)) IN ring_carrier
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv))`
                    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0; RING_0];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `?s0. s0 IN ring_carrier (fraction_ring(adic_completion_ring
      (ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv)) /\
                     ring_mul (fraction_ring(adic_completion_ring
                         (ring_of_integers (quadratic_ring (k:A ring) (ring_0
                         k,d0:A))) vv)) s0 s0 = (adic_completion_field_hom
                         (ring_of_integers (k:A ring),ring_of_integers
                         (quadratic_ring (k:A ring) (ring_0 k,d0:A))) (\x:A.
                         x,ring_0 k) v vv) (ring_sub
                         (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) v)) (ring_pow
                         (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) v)) t 2) (ring_mul
                         (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) v)) (ring_of_num
                         (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) v)) 4) dd))`
                         STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(quadratic_ring (k:A ring) (ring_0 k,d0:A))`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (quadratic_ring
       (k:A ring) (ring_0 k,d0:A))) vv))`;
      `\a:A#A. finite_adele_map (ring_of_integers (quadratic_ring (k:A ring)
          (ring_0 k,d0:A)),(quadratic_ring (k:A ring) (ring_0 k,d0:A))) I a
          vv`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`(quadratic_ring (k:A ring) (ring_0 k,d0:A))`;
        `(fraction_ring(adic_completion_ring (ring_of_integers
        (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv))`;
      `\a:A#A. finite_adele_map (ring_of_integers (quadratic_ring (k:A ring)
          (ring_0 k,d0:A)),(quadratic_ring (k:A ring) (ring_0 k,d0:A))) I a
          vv`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(ring_0 k,ring_1 k):A#A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`(ring_0 k,ring_1 k):A#A`; `2`]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `finite_adele_map (ring_of_integers (quadratic_ring (k:A
        ring) (ring_0 k,d0:A)),(quadratic_ring (k:A ring) (ring_0 k,d0:A))) I
        (d0:A,ring_0 k) vv =
                  ring_mul (fraction_ring(adic_completion_ring
                      (ring_of_integers (quadratic_ring (k:A ring) (ring_0
                      k,d0:A))) vv)) ((adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                      (quadratic_ring (k:A ring) (ring_0 k,d0:A))) (\x:A.
                      x,ring_0 k) v vv) (ring_sub
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) (ring_pow
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) t 2) (ring_mul
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) (ring_of_num
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (k:A ring)) v)) 4) dd))) (ring_pow
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv))
                      ((adic_completion_field_hom (ring_of_integers (k:A
                      ring),ring_of_integers (quadratic_ring (k:A ring)
                      (ring_0 k,d0:A))) (\x:A. x,ring_0 k) v vv) c0) 2)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `finite_adele_map (ring_of_integers (quadratic_ring (k:A
         ring) (ring_0 k,d0:A)),(quadratic_ring (k:A ring) (ring_0 k,d0:A)))
         I (d0:A,ring_0 k) vv =
                    (adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (quadratic_ring (k:A ring)
                        (ring_0 k,d0:A))) (\x:A. x,ring_0 k) v vv)
                        (finite_adele_map (ring_of_integers k,k) I d0 v)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) v))`; `(fraction_ring(adic_completion_ring
          (ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
          vv))`; `(adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
          (\x:A. x,ring_0 k) v vv)`] RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) v))`; `(fraction_ring(adic_completion_ring
          (ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
          vv))`; `(adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
          (\x:A. x,ring_0 k) v vv)`] RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    DISCH_TAC THEN
    EXISTS_TAC `ring_mul (fraction_ring(adic_completion_ring
        (ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv))
      (finite_adele_map (ring_of_integers (quadratic_ring (k:A ring) (ring_0
          k,d0:A)),(quadratic_ring (k:A ring) (ring_0 k,d0:A))) I (ring_0
          k,ring_1 k) vv)
      (ring_inv (fraction_ring(adic_completion_ring (ring_of_integers
          (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv))
          ((adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
          (\x:A. x,ring_0 k) v vv) c0))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SQUARE_CLASS_SCALE THEN
    EXISTS_TAC `(adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
        (\x:A. x,ring_0 k) v vv) c0` THEN ASM_SIMP_TAC[RING_INV;
        FIELD_MUL_RINV];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~(ring_of_num (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) v)) 2 = ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `2`]
      ADIC_COMPLETION_FRACTION_RING_OF_NUM_NZ) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) v))`; `(fraction_ring(adic_completion_ring (ring_of_integers
      (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv))`;
      `(adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
      (\x:A. x,ring_0 k) v vv)`;
    `t:(num->A->bool)#(num->A->bool)->bool`;
    `dd:(num->A->bool)#(num->A->bool)->bool`;
    `s0:(num->A#A->bool)#(num->A#A->bool)->bool`]
    QUADRATIC_RING_SQRT_DISCR_NORM_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:((num->A->bool)#(num->A->bool)->bool)#
    ((num->A->bool)#(num->A->bool)->bool)->(num->A#A->bool)#(num->A#A->
        bool)->bool`
    STRIP_ASSUME_TAC)) THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(quadratic_ring (k:A ring) (ring_0
      k,d0:A))`; `(quadratic_ring (l:B ring) (ring_0 l,(h:A->B) d0))`;
      `h:A->B`;
    `\x:A. x,ring_0 (k:A ring)`; `\x:B. x,ring_0 (l:B ring)`;
    `\(x,y). (h:A->B) x,h y`; `v:A->bool`; `w:B->bool`; `vv:(A#A)->bool`;
    `adic_completion_ring (ring_of_integers (k:A ring)) v`;
        `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        v))`; `(fraction_ring(adic_completion_ring (ring_of_integers (l:B
        ring)) w))`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (quadratic_ring
        (k:A ring) (ring_0 k,d0:A))) vv))`; `(adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v w)`;
        `(adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
        (\x:A. x,ring_0 k) v vv)`;
    `ordv:((num->A->bool)#(num->A->bool)->bool)->int`; `sg:B->B`;
    `th:((num->B->bool)#(num->B->bool)->bool)->
        (num->B->bool)#(num->B->bool)->bool`;
    `(ph:((num->A->bool)#(num->A->bool)->bool)#
      ((num->A->bool)#(num->A->bool)->bool)->
      (num->A#A->bool)#(num->A#A->bool)->bool) (ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          v)),ring_1 (fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) v)))`]
    EXISTS_UNITS_PROD_TENSOR_MAP_ITERATE_EQ_TMUL_ONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `!a. a IN ring_carrier (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) v))
                    ==> (th:((num->B->bool)#(num->B->bool)->bool)->
                        (num->B->bool)#(num->B->bool)->bool)
                            ((adic_completion_field_hom (ring_of_integers
                            (k:A ring),ring_of_integers (l:B ring)) h v w) a)
                            = (adic_completion_field_hom (ring_of_integers
                            (k:A ring),ring_of_integers (l:B ring)) h v w) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) h v w) a IN ring_carrier
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        w))` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) w)) ((adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v w) t) =
      (adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) h v w) (ring_neg
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
      t) /\
                ring_neg (fraction_ring(adic_completion_ring
                    (ring_of_integers (l:B ring)) w))
                    ((adic_completion_field_hom (ring_of_integers (k:A
                    ring),ring_of_integers (l:B ring)) h v w) dd) =
                    (adic_completion_field_hom (ring_of_integers (k:A
                    ring),ring_of_integers (l:B ring)) h v w) (ring_neg
                    (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) v)) dd)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_NEG]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) v))`; `(fraction_ring(adic_completion_ring
      (ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A))) vv))`;
      `(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      w))`; `(adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (quadratic_ring (k:A ring) (ring_0 k,d0:A)))
      (\x:A. x,ring_0 k) v vv)`; `(adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v w)`;
    `ring_neg (fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) v)) t`; `ring_neg (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)) dd`;
    `ph:((num->A->bool)#(num->A->bool)->bool)#
      ((num->A->bool)#(num->A->bool)->bool)->
      (num->A#A->bool)#(num->A#A->bool)->bool`;
    `th:((num->B->bool)#(num->B->bool)->bool)->
        (num->B->bool)#(num->B->bool)->bool`;
    `extension_degree(k:A ring,l:B ring) h`]
    QUADRATIC_RING_TENSOR_LIFT_NORM) THEN
  ASM_SIMP_TAC[RING_NEG] THEN ASM_SMT_TAC[]));;

(* Galois form. That x is a square is written ?a. x = a a.                  *)
let EXISTS_ISNORMOF_OF_ISFIELD_TENSOR_OF_NOT_ISSQUARE_DISCR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) ov kv ordv (sg:B->B)
   (c:((num->A->bool)#(num->A->bool)->bool)^2^2).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
      sg IN group_carrier(galois_group(k,l) h) /\
      ~(sg = group_id(galois_group(k,l) h)) /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) h v
           ==> ramification_index (ring_of_integers k,ring_of_integers l)
                 h P = 1) /\
      ov = adic_completion_ring (ring_of_integers k) v /\
      kv = fraction_ring ov /\
      ordv = dedekind_valuation (ov,kv)
               (ring_fractionate ov {a | ring_regular ov a})
               (ideal_generated ov
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                         v)) /\
      field(completion_fibre (k,l) h v) /\
      c IN group_carrier(general_linear_group kv) /\
      ~(?a. a IN ring_carrier kv /\
            ring_sub kv (ring_pow kv (ring_matrix_trace kv c) 2)
              (ring_mul kv (ring_of_num kv 4) (ring_matrix_det kv c)) =
            ring_mul kv a a) /\
      &(extension_degree(k,l) h) divides ordv(ring_matrix_det kv c)
      ==> ?d. d IN group_carrier
                     (general_linear_group(completion_fibre (k,l) h v)) /\
              is_norm_of (kv,completion_fibre (k,l) h v)
                (completion_fibre_hom (k,l) h v)
                (sigma_tensor (k,l) h v sg) (extension_degree(k,l) h) c d`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `kv:((num->A->bool)#(num->A->bool)->bool)ring`; `sg:B->B`]
    EXISTS_EXTENSION_ALGEQUIV_ADICCOMPLETION_OF_ISFIELD_TENSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
  DISCH_THEN(MP_TAC o SPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers l)
       w):((num->B->bool)#(num->B->bool)->bool)ring`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) v w`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
      `th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ISNORMOF_COMPLETION_FIBRE_OF_QUADRATIC_RING_NORM THEN
  MAP_EVERY EXISTS_TAC
   [`w:B->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers l)
        w):((num->B->bool)#(num->B->bool)->bool)ring`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) v w`;
           `th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->
           B->bool)->bool)`] THEN
  ASM_REWRITE_TAC[]  THEN
  SUBGOAL_THEN `~(v = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = {ring_0(ring_of_integers (k:A ring))})` THEN
    REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `ring_homomorphism(kv:((num->A->bool)#(num->A->bool)->
      bool)ring,fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring)) w)) (adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (h:A->B) v w)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_ADIC_COMPLETION_FIELD_HOM_SING_FIBRE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(kv:((num->A->bool)#(num->A->bool)->bool)ring)`
      ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (ring_of_integers
      (l:B ring)) w))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
       `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w)`]
      ISOMORPHIC_RING_FIELDNESS) THEN
    REWRITE_TAC[isomorphic_ring] THEN ANTS_TAC THENL
     [EXISTS_TAC `\x:(B->bool)->((num->B->bool)#(num->B->bool)->bool). x w`
         THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (kv:((num->A->bool)#(num->A->bool)->bool)ring)
      (c:((num->A->bool)#(num->A->bool)->bool)^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
       group_carrier(general_linear_group kv)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_TRACE_MAP (CONJ (ASSUME
      `ring_homomorphism(kv:((num->A->bool)#(num->A->bool)->
      bool)ring,fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring)) w)) (adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (h:A->B) v w)`)
      (ASSUME `ring_matrix (kv:((num->A->bool)#(num->A->bool)->bool)ring)
          (c:((num->A->bool)#(num->A->bool)->bool)^2^2)`));
    MATCH_MP RING_MATRIX_DET_MAP (CONJ (ASSUME
        `ring_homomorphism(kv:((num->A->bool)#(num->A->bool)->
        bool)ring,fraction_ring(adic_completion_ring (ring_of_integers (l:B
        ring)) w)) (adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (h:A->B) v w)`)
      (ASSUME `ring_matrix (kv:((num->A->bool)#(num->A->bool)->bool)ring)
          (c:((num->A->bool)#(num->A->bool)->bool)^2^2)`))] THEN
  ASM_CASES_TAC
   `?delta. delta IN ring_carrier(fraction_ring(adic_completion_ring
       (ring_of_integers (l:B ring)) w)) /\
            ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
                (l:B ring)) w)) delta delta =
            adic_completion_field_hom (ring_of_integers (k:A
                ring),ring_of_integers (l:B ring)) (h:A->B) v w (ring_sub kv
                (ring_pow kv (ring_matrix_trace kv
                (c:((num->A->bool)#(num->A->bool)->bool)^2^2)) 2)
                    (ring_mul kv (ring_of_num kv 4) (ring_matrix_det kv c)))`
                        THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `delta:((num->B->bool)#(num->B->bool)->bool)`
       STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`kv:((num->A->bool)#(num->A->bool)->bool)ring`;
        `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        w)`; `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (h:A->B) v w`;
        `th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)`;
      `extension_degree(k:A ring,l:B ring) (h:A->B)`;
      `ring_matrix_trace kv (c:((num->A->bool)#(num->A->bool)->bool)^2^2)`;
          `ring_matrix_det kv (c:((num->A->bool)#(num->A->bool)->bool)^2^2)`;
      `delta:((num->B->bool)#(num->B->bool)->bool)`]
          QUADRATIC_RING_SQUARE_DISCR_ITER_NORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_MATRIX_DET] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms];
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC ADIC_COMPLETION_FRACTION_RING_OF_NUM_NZ THEN
        ASM_REWRITE_TAC[ARITH];
        REWRITE_TAC[ring_matrix_trace; RING_SUM];
        DISCH_TAC THEN
        UNDISCH_TAC `(c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            group_carrier(general_linear_group kv)` THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT]];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    (SUBGOAL_THEN
   `!y. y IN ring_carrier (l:B ring)
        ==> (th:((num->B->bool)#(num->B->bool)->bool)->
                ((num->B->bool)#(num->B->bool)->bool))
              (finite_adele_map (ring_of_integers l,l) I y w) =
            finite_adele_map (ring_of_integers l,l) I ((sg:B->B) y) w`
  ASSUME_TAC THENL
   [(X_GEN_TAC `y:B` THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k,l) (h:A->B) v` ASSUME_TAC
        THENL
   [ASM_REWRITE_TAC[IN_SING]; ALL_TAC]) THEN
    (SUBGOAL_THEN `prime_ideal (ring_of_integers l) (w:B->bool) /\
                IMAGE (h:A->B) v SUBSET w` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:B->bool) IN prime_fibre (k,l) (h:A->B) v` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC]) THEN
    (SUBGOAL_THEN `~(w = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC]) THEN
    (SUBGOAL_THEN `IMAGE (sg:B->B) w = w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`;
                   `w:B->bool`] GALOIS_GROUP_IMAGE_PRIME_FIBRE) THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC]) THEN
    (SUBGOAL_THEN `completion_fibre_map (k,l) (h:A->B) v (y:B) IN
                ring_carrier (completion_fibre (k,l) h v)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w:B->bool`;
                 `y:B`] ADIC_COMPLETION_FIELD_HOM_GALOIS_FINITE_ADELE_MAP)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)) THEN
    (SUBGOAL_THEN `completion_fibre_map (k,l) (h:A->B) v (y:B) w =
                finite_adele_map (ring_of_integers l,l) I y w`
   (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `completion_fibre_map (k,l) (h:A->B) v (y:B)`;
                 `w:B->bool`; `w:B->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)) THEN
    (MP_TAC(MATCH_MP (ISPEC `completion_fibre_map (k,l) (h:A->B) v (y:B)`
   (ASSUME `!x:(B->bool)->((num->B->bool)#(num->B->bool)->bool).
      x IN ring_carrier (completion_fibre (k,l) (h:A->B) v)
      ==> sigma_tensor (k,l) h v (sg:B->B) x (w:B->bool) =
          (th:((num->B->bool)#(num->B->bool)->bool)->
              ((num->B->bool)#(num->B->bool)->bool)) (x w)`))
   (ASSUME `completion_fibre_map (k,l) (h:A->B) v (y:B) IN
                ring_carrier (completion_fibre (k,l) h v)`)) THEN
  REWRITE_TAC[sigma_tensor; RESTRICTION] THEN ASM_REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));
    ALL_TAC] THEN
  (SUBGOAL_THEN
   `ring_matrix_trace kv (c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      ring_carrier kv /\
    ring_matrix_det kv c IN ring_carrier kv /\
    ~(ring_matrix_det kv c = ring_0 kv)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_matrix_trace; RING_SUM];
      REWRITE_TAC[RING_MATRIX_DET];
      DISCH_TAC THEN
      UNDISCH_TAC `(c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                   group_carrier(general_linear_group kv)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_UNIT_0;
        ASSUME `ring_matrix_det kv
            (c:((num->A->bool)#(num->A->bool)->bool)^2^2) =
                ring_0 kv`] THEN
      REWRITE_TAC[TRIVIAL_RING_10] THEN
      MP_TAC(MATCH_MP FIELD_NONTRIVIAL
        (ASSUME `field (kv:((num->A->bool)#(num->A->bool)->bool)ring)`)) THEN
      CONV_TAC TAUT];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`;
   `sg:B->B`; `ov:(num->A->bool)ring`;
   `kv:((num->A->bool)#(num->A->bool)->bool)ring`;
   `ordv:((num->A->bool)#(num->A->bool)->bool)->int`;
   `th:((num->B->bool)#(num->B->bool)->bool)->
       ((num->B->bool)#(num->B->bool)->bool)`;
   `ring_matrix_trace kv (c:((num->A->bool)#(num->A->bool)->bool)^2^2)`;
   `ring_matrix_det kv (c:((num->A->bool)#(num->A->bool)->bool)^2^2)`]
   QUADRATIC_RING_NONSQUARE_DISCR_COMPLETION_NORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]))]));;

(* INERT FORM: L (x)_K K_v = L_w, i.e. the fibre of v is one prime w (fibre *)
(* {w}); it is then a wrapper of                                           *)
(* EXISTS_ISNORMOF_OF_ISFIELD_TENSOR_OF_NOT_ISSQUARE_DISCR. Galois form.   *)
let EXISTS_ISNORMOF_OF_NOT_ISSQUARE_DISCR_OF_RAMIFICATIONIDX_EQ_ONE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) ov kv ordv
   (sg:B->B) (c:((num->A->bool)#(num->A->bool)->bool)^2^2).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
      sg IN group_carrier(galois_group(k,l) h) /\
      ~(sg = group_id(galois_group(k,l) h)) /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) h v
           ==> ramification_index (ring_of_integers k,ring_of_integers l)
                 h P = 1) /\
      prime_fibre (k,l) h v = {w} /\
      ov = adic_completion_ring (ring_of_integers k) v /\
      kv = fraction_ring ov /\
      ordv = dedekind_valuation (ov,kv)
               (ring_fractionate ov {a | ring_regular ov a})
               (ideal_generated ov
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                         v)) /\
      c IN group_carrier(general_linear_group kv) /\
      ~(?a. a IN ring_carrier kv /\
            ring_sub kv (ring_pow kv (ring_matrix_trace kv c) 2)
              (ring_mul kv (ring_of_num kv 4) (ring_matrix_det kv c)) =
            ring_mul kv a a) /\
      &(extension_degree(k,l) h) divides ordv(ring_matrix_det kv c)
      ==> ?d. d IN group_carrier
                     (general_linear_group(completion_fibre (k,l) h v)) /\
              is_norm_of (kv,completion_fibre (k,l) h v)
                (completion_fibre_hom (k,l) h v)
                (sigma_tensor (k,l) h v sg) (extension_degree(k,l) h) c d`,
  MP_TAC EXISTS_ISNORMOF_OF_ISFIELD_TENSOR_OF_NOT_ISSQUARE_DISCR THEN
  DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `ov:(num->A->bool)ring`;
    `kv:((num->A->bool)#(num->A->bool)->bool)ring`;
    `ordv:((num->A->bool)#(num->A->bool)->bool)->int`; `sg:B->B`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC COMPLETION_FIBRE_FIELD_SINGLETON THEN
  EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k,l) (h:A->B) v` MP_TAC THENL
   [ASM_REWRITE_TAC[IN_SING]; SIMP_TAC[prime_fibre; IN_ELIM_THM]]);;

the_interface := basechangeinert_saved_interface;;
