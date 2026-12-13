(* ========================================================================= *)
(* Taylor-Wiles primes for the dual Selmer group: towards the input of       *)
(* TAYLOR_WILES_TANGENT_BOUND_Q (twtangent.ml). For a residual               *)
(* representation r of G_{Q,S} over a finite field k of odd characteristic   *)
(* p, V = free_module k {i | i < 2} with rb = matrix_action k r, ad^0 =      *)
(* trace_zero_module k V and the mod-p cyclotomic character chi, the module  *)
(* of the dual Selmer group is Ms = dual_module k ad^0 with acts g =         *)
(* hom_module_action G ad^0 (conjugation) (\g. ring_mul k (chi g)) g. B1:    *)
(* when the characteristic does not divide |s|, X |-> (Y |-> module_trace k  *)
(* (free_module k s) (X o Y)) is an isomorphism of G-modules from ad^0 with  *)
(* the action chi(g) (rb g X rb g^-1) onto Ms                                *)
(* (DUAL_MODULE_TRACE_ZERO_TWIST). B2: for rb absolutely irreducible on G    *)
(* and on every subgroup of index 2 (the hypothesis hTW), Ms^G = {0}         *)
(* (GROUP_INVARIANTS_DUAL_TWIST_TRIVIAL), in span form. B3: H^1 of a finite  *)
(* image vanishes: for r with finite image, chi with values of order         *)
(* dividing p - 1, 2 in its image and trivial where r is scalar, and no line *)
(* stable under r(G), every crossed homomorphism into Ms that vanishes on    *)
(* ker r is principal (CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_FINITE_IMAGE).  *)
(* B4: if moreover Ms^G = {0} and a set n contains the commutators, a        *)
(* crossed homomorphism into Ms that is not principal is nonzero at some t   *)
(* in n with r t = 1 (CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_KERNEL). B5: a   *)
(* trace-zero matrix orthogonal to every regular element of r(G), for r(G)   *)
(* with no stable line and split characteristic polynomials, is 0            *)
(* (GENERAL_LINEAR_GROUP_REGULAR_TRACE_ORTHOGONAL_2); so every nonzero f in  *)
(* Ms is nonzero at some z in ad^0 fixed by a regular element                *)
(* (REGULAR_COMMUTANT_NOT_IN_KERNEL_2). B6a: the line form of irreducibility *)
(* passes to a normal subgroup with cyclic quotient under hTW                *)
(* (GENERAL_LINEAR_GROUP_NORMAL_CYCLIC_NO_LINE_2), and B4's t gives a seed,  *)
(* an s with r s regular and c s outside (s - 1)Ms                           *)
(* (CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_SEED). B6b-B8 are in twprimesq.ml. *)
(* twprimes assumes that if p = 3, then 9 does not divide the size of the    *)
(* image of r; this holds for rhobar = rhobar_{E,3} tensor k, which has      *)
(* image inside GL_2(F_3), of order 48. The discharge lemmas give it for any *)
(* r that factors through GL_2(F_3) by an injective base change              *)
(* (MATRIX_ACTION_BASE_CHANGE_F3_IMAGE_NOT_9, from                           *)
(* MATRIX_ACTION_BASE_CHANGE_IMAGE_CARD: the image then divides |GL_N(F)|).  *)
(* The number of primes is counted over k.                                   *)
(*                                                                           *)
(* B3 uses Library/dickson.ml (DICKSON_GENERAL_LINEAR_SUBFIELD). B5 and B6a  *)
(* use it too (eigenvectors and lines in rank 2). B6b-B8, which need the     *)
(* density theorem, are in twprimesq.ml, which needs twprimes.ml and         *)
(* galrepfrob.ml.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 45 of the 52 theorems of this file are kept.  *)

needs "FLT/galrep.ml";;
needs "FLT/galrepdeform.ml";;
needs "FLT/adjointzero.ml";;
needs "Library/dickson.ml";;

(* ------------------------------------------------------------------------- *)
(* The trace form on ad^0 and the dual twist (B1). With a finite basis b of  *)
(* M, trace_zero_module k M has the trace-zero endomorphisms as carrier and  *)
(* the operations of hom_module k (M,M) (TRACE_ZERO_MODULE); (X,Y) |-> tr(X  *)
(* o Y) is bilinear (MODULE_TRACE_PAIRING) and, when the characteristic does *)
(* not divide |b|, nondegenerate on ad^0 (TRACE_ZERO_FORM_NONDEGENERATE).    *)
(* The map X |-> tr(X o -) intertwines the twisted conjugation action on     *)
(* ad^0 with acts, and is a module isomorphism onto the k-dual               *)
(* (DUAL_MODULE_TRACE_ZERO_TWIST).                                           *)
(* ------------------------------------------------------------------------- *)

let TRACE_ZERO_MODULE = prove
 (`!(k:A ring) (M:B group#(A->B->B)) b.
        module k M /\ FINITE b /\ module_basis k M b
        ==> module k (trace_zero_module k M) /\
            group_carrier(FST(trace_zero_module k M)) =
            {f | f IN group_carrier(FST(hom_module k (M,M))) /\
                 module_trace k M f = ring_0 k} /\
            group_id(FST(trace_zero_module k M)) =
            group_id(FST(hom_module k (M,M))) /\
            group_mul(FST(trace_zero_module k M)) =
            group_mul(FST(hom_module k (M,M))) /\
            SND(trace_zero_module k M) = SND(hom_module k (M,M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule (k:A ring) (hom_module k (M,M:B group#(A->B->B)))
      {f | f IN group_carrier(FST(hom_module k (M,M))) /\
           module_trace k M f = ring_0 k}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `FST(hom_module (k:A ring) (M,M:B group#(A->B->B)))`;
      `SND(hom_module (k:A ring) (M,M:B group#(A->B->B)))`;
      `ring_additive_group(k:A ring)`; `ring_mul(k:A ring)`;
      `module_trace (k:A ring) (M:B group#(A->B->B))`]
     SUBMODULE_GROUP_KERNEL) THEN
    REWRITE_TAC[PAIR; group_kernel; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
    ASM_SIMP_TAC[HOM_MODULE_GEN] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
      MODULE_HOMOMORPHISM_MODULE_TRACE) THEN
    ASM_REWRITE_TAC[ring_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{f | f IN group_carrier(FST(hom_module (k:A ring) (M,M:B group#(A->B->B))))
         /\ module_trace k M f = ring_0 k} subgroup_of
    FST(hom_module k (M,M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `FST(hom_module (k:A ring) (M,M:B group#(A->B->B)))`;
      `SND(hom_module (k:A ring) (M,M:B group#(A->B->B)))`]
     SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[trace_zero_module] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `FST(hom_module (k:A ring) (M,M:B group#(A->B->B)))`;
    `SND(hom_module (k:A ring) (M,M:B group#(A->B->B)))`]
   MODULE_SUBMODULE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[HOM_MODULE_GEN]; ASM_REWRITE_TAC[]]);;

let MODULE_TRACE_PAIRING = prove
 (`!(k:A ring) (M:B group#(A->B->B)) b.
        module k M /\ FINITE b /\ module_basis k M b
        ==> (!X Y. X IN group_carrier(FST(hom_module k (M,M))) /\
                   Y IN group_carrier(FST(hom_module k (M,M)))
                   ==> module_trace k M (X o Y) IN ring_carrier k) /\
            (!X Y Z. X IN group_carrier(FST(hom_module k (M,M))) /\
                     Y IN group_carrier(FST(hom_module k (M,M))) /\
                     Z IN group_carrier(FST(hom_module k (M,M)))
                     ==> module_trace k M
                           (X o group_mul (FST(hom_module k (M,M))) Y Z) =
                         ring_add k (module_trace k M (X o Y))
                                    (module_trace k M (X o Z)) /\
                         module_trace k M
                           (group_mul (FST(hom_module k (M,M))) X Y o Z) =
                         ring_add k (module_trace k M (X o Z))
                                    (module_trace k M (Y o Z))) /\
            (!c X Y. c IN ring_carrier k /\
                     X IN group_carrier(FST(hom_module k (M,M))) /\
                     Y IN group_carrier(FST(hom_module k (M,M)))
                     ==> module_trace k M (X o SND(hom_module k (M,M)) c Y) =
                         ring_mul k c (module_trace k M (X o Y)) /\
                         module_trace k M (SND(hom_module k (M,M)) c X o Y) =
                         ring_mul k c (module_trace k M (X o Y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!f:B->B. module_homomorphism k (M,M:B group#(A->B->B)) f
             ==> (!x. x IN group_carrier(FST M) ==> f x IN
                  group_carrier(FST M)) /\
                 (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                        ==> f(group_mul (FST M) x y) =
                            group_mul (FST M) (f x) (f y)) /\
                 (!c x. c IN ring_carrier k /\ x IN group_carrier(FST M)
                        ==> f(SND M c x) = SND M c (f x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g:B->B. module_homomorphism k (M,M:B group#(A->B->B)) f /\
               module_homomorphism k (M,M) g
               ==> module_homomorphism k (M,M) (f o g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `b:B->bool` THEN
    ASM_SIMP_TAC[];
    TRANS_TAC EQ_TRANS
     `module_trace (k:A ring) (M:B group#(A->B->B))
        (\x. group_mul (FST M) (((X:B->B) o (Y:B->B)) x)
                               (((X:B->B) o (Z:B->B)) x))`;
    TRANS_TAC EQ_TRANS
     `module_trace (k:A ring) (M:B group#(A->B->B))
        (\x. group_mul (FST M) (((X:B->B) o (Z:B->B)) x)
                               (((Y:B->B) o (Z:B->B)) x))`;
    TRANS_TAC EQ_TRANS
     `module_trace (k:A ring) (M:B group#(A->B->B))
        (\x. SND M (c:A) (((X:B->B) o (Y:B->B)) x))`;
    TRANS_TAC EQ_TRANS
     `module_trace (k:A ring) (M:B group#(A->B->B))
        (\x. SND M (c:A) (((X:B->B) o (Y:B->B)) x))`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC MODULE_TRACE_EQ THEN
     X_GEN_TAC `x:B` THEN DISCH_TAC THEN
     REWRITE_TAC[o_THM; RESTRICTION] THEN ASM_SMT_TAC[];
     ALL_TAC]) THENL
   [MATCH_MP_TAC MODULE_TRACE_ADD; MATCH_MP_TAC MODULE_TRACE_ADD;
    MATCH_MP_TAC MODULE_TRACE_SMUL; MATCH_MP_TAC MODULE_TRACE_SMUL] THEN
  EXISTS_TAC `b:B->bool` THEN ASM_SIMP_TAC[]);;

let TRACE_ZERO_FORM_NONDEGENERATE = prove
 (`!(k:A ring) (M:B group#(A->B->B)) b X.
        field k /\ module k M /\ FINITE b /\ module_basis k M b /\
        ~(ring_char k divides CARD b) /\
        X IN group_carrier(FST(trace_zero_module k M)) /\
        (!Y. Y IN group_carrier(FST(trace_zero_module k M))
             ==> module_trace k M (X o Y) = ring_0 k)
        ==> X = group_id(FST(trace_zero_module k M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    TRACE_ZERO_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "carT")
   (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)))) THEN
  USE_THEN "carT" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_TRACE_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tr") THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_HOMOMORPHISM_MODULE_TRACE) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE; ring_module; RING_ADDITIVE_GROUP;
                  FST; SND] THEN
  DISCH_THEN(LABEL_TAC "trh") THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "inE" o REWRITE_RULE[EXTENSION; IN_ELIM_THM] o CONJUNCT1)) THEN
  REWRITE_TAC[HOM_MODULE_ID] THEN
  SUBGOAL_THEN
   `(X:B->B) IN EXTENSIONAL(group_carrier(FST(M:B group#(A->B->B)))) /\
    module_homomorphism (k:A ring) (M,M) X`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "inE" (fun th -> ASM_SMT_TAC[th]); ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC
    `group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  UNDISCH_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
  SPEC_TAC(`x:B`,`x:B`) THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`;
                 `b:B->bool`; `X:B->B`] MODULE_TRACE_FORM_NONDEGENERATE) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `Y:B->B` THEN DISCH_TAC THEN
  ABBREV_TAC `RY = RESTRICTION (group_carrier(FST(M:B group#(A->B->B))))
              (Y:B->B)` THEN
  ABBREV_TAC `Id = RESTRICTION (group_carrier(FST(M:B group#(A->B->B))))
              (\x:B. x)` THEN
  SUBGOAL_THEN
   `(RY:B->B) IN group_carrier(FST(hom_module (k:A ring)
                                   (M,M:B group#(A->B->B))))
    /\ (Id:B->B) IN group_carrier(FST(hom_module k (M,M:B group#(A->B->B))))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "inE" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXPAND_TAC ["RY"; "Id"] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION_GEN;
                 MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  REMOVE_THEN "inE" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `module_trace (k:A ring) (M:B group#(A->B->B)) ((X:B->B) o Y) =
    module_trace k M (X o RY) /\
    module_trace k M (X o Id) = module_trace k M X /\
    module_trace k M (Id:B->B) = ring_of_num k (CARD(b:B->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN EXPAND_TAC "RY" THEN
      SIMP_TAC[o_THM; RESTRICTION];
      MATCH_MP_TAC MODULE_TRACE_EQ THEN EXPAND_TAC "Id" THEN
      SIMP_TAC[o_THM; RESTRICTION];
      TRANS_TAC EQ_TRANS
        `module_trace (k:A ring) (M:B group#(A->B->B)) (\x:B. x)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_TRACE_EQ THEN EXPAND_TAC "Id" THEN
        SIMP_TAC[RESTRICTION];
        MATCH_MP_TAC MODULE_TRACE_ID THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = module_trace (k:A ring) (M:B group#(A->B->B)) RY` THEN
  ABBREV_TAC `n = ring_of_num (k:A ring) (CARD(b:B->bool))` THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier(k:A ring) /\ (n:A) IN ring_carrier k /\
    ~(n = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "n"] THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    USE_THEN "trh" (fun th -> ASM_SMT_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `Y0 = group_mul (FST(hom_module (k:A ring) (M,M:B group#(A->B->B))))
           (SND(hom_module k (M,M)) n RY)
           (SND(hom_module k (M,M)) (ring_neg k t) Id)` THEN
  SUBGOAL_THEN
   `(Y0:B->B) IN group_carrier(FST(hom_module (k:A ring)
                                   (M,M:B group#(A->B->B))))
    /\ SND(hom_module k (M,M:B group#(A->B->B))) n RY IN
      group_carrier(FST(hom_module k (M,M))) /\
    SND(hom_module k (M,M:B group#(A->B->B))) (ring_neg k t) Id IN
      group_carrier(FST(hom_module k (M,M)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `FST(hom_module (k:A ring) (M,M:B group#(A->B->B)))`;
                   `SND(hom_module (k:A ring) (M,M:B group#(A->B->B)))`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN EXPAND_TAC "Y0" THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_trace (k:A ring) (M:B group#(A->B->B)) (X o (Y0:B->B)) =
                ring_0 k` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; EXPAND_TAC "Y0"] THEN
    USE_THEN "trh" (fun th -> ASM_SIMP_TAC[th; RING_NEG]) THEN
    MATCH_MP_TAC(RING_RULE
     `(n:A) IN ring_carrier k /\ (t:A) IN ring_carrier k
      ==> ring_add (k:A ring) (ring_mul k n t) (ring_mul k (ring_neg k t) n) =
          ring_0 k`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rand(concl th) = `Y0:B->B`)) THEN
  USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th; RING_NEG]) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL; RING_NEG] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:A`;
                 `module_trace (k:A ring) (M:B group#(A->B->B))
                  ((X:B->B) o RY)`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]));;

let DUAL_MODULE_TRACE_ZERO_TWIST = prove
 (`!(k:K ring) (G:H group) (s:I->bool) (act:H->(I->K)->I->K)
                (chi:H->K).
        field k /\ FINITE(ring_carrier k) /\ FINITE s /\
        ~(ring_char k divides CARD s) /\
        group_module k G (free_module k s) act /\
        (!g. g IN group_carrier G ==> chi g IN ring_carrier k)
        ==> group_module_homomorphism k G
              (trace_zero_module k (free_module k s),
               dual_module k (trace_zero_module k (free_module k s)))
              ((\g X. SND(trace_zero_module k (free_module k s)) (chi g)
                        (hom_module_action G (free_module k s) act act g X)),
               hom_module_action G (trace_zero_module k (free_module k s))
                 (hom_module_action G (free_module k s) act act)
                 (\g. ring_mul k (chi g)))
              (\X. RESTRICTION
                     (group_carrier(FST(trace_zero_module k (free_module k s))))
                     (\Y. module_trace k (free_module k s) (X o Y))) /\
            module_isomorphism k
              (trace_zero_module k (free_module k s),
               dual_module k (trace_zero_module k (free_module k s)))
              (\X. RESTRICTION
                     (group_carrier(FST(trace_zero_module k (free_module k s))))
                     (\Y. module_trace k (free_module k s) (X o Y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (ABBREV_TAC `b = IMAGE (free_module_basis (k:K ring) (s:I->bool)) s`) THEN
    (SUBGOAL_THEN
     `FINITE(b:(I->K)->bool) /\ module_basis k (free_module k (s:I->bool)) b /\
      CARD b = CARD s`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN
      ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_FREE_MODULE] THEN
      MP_TAC(ISPECL [`k:K ring`; `s:I->bool`] CARD_IMAGE_FREE_MODULE_BASIS) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; HAS_SIZE];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:I->bool)`;
                   `b:(I->K)->bool`] TRACE_ZERO_MODULE) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "inT" o REWRITE_RULE[EXTENSION; IN_ELIM_THM])
      (CONJUNCTS_THEN2 (LABEL_TAC "idT") (CONJUNCTS_THEN2 (LABEL_TAC "mulT")
        (LABEL_TAC "smulT")))))) THEN
    (MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:I->bool)`;
                   `b:(I->K)->bool`] MODULE_TRACE_PAIRING) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr1") (CONJUNCTS_THEN2
      (LABEL_TAC "tr2") (LABEL_TAC "tr3")))) THEN
    (LABEL_TAC "inD" (GEN `f:((I->K)->I->K)->K`
     (MP (ISPECL [`k:K ring`;
                  `trace_zero_module (k:K ring) (free_module k (s:I->bool))`;
                  `f:((I->K)->I->K)->K`] IN_DUAL_MODULE)
         (ASSUME `module (k:K ring)
                    (trace_zero_module k (free_module k (s:I->bool)))`)))) THEN
    (MP_TAC(ISPECL [`k:K ring`;
                   `trace_zero_module (k:K ring) (free_module k (s:I->bool))`]
      DUAL_MODULE_APPLY) THEN
    DISCH_THEN(LABEL_TAC "appD")) THEN
    (SUBGOAL_THEN
     `module (k:K ring)
      (dual_module k (trace_zero_module k (free_module k (s:I->bool))))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_DUAL_MODULE]; ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!X. X IN group_carrier(FST(trace_zero_module (k:K ring)
                                  (free_module k (s:I->bool))))
          ==> RESTRICTION (group_carrier(FST(trace_zero_module k
                                             (free_module k s))))
                (\Y. module_trace k (free_module k s) (X o Y)) IN
              group_carrier(FST(dual_module k (trace_zero_module k
                                                  (free_module k s))))`
    (LABEL_TAC "C1") THENL
     [X_GEN_TAC `X:(I->K)->I->K` THEN DISCH_TAC THEN
      USE_THEN "inD" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      SUBGOAL_THEN
       `(!Y Z. Y IN group_carrier(FST(trace_zero_module (k:K ring)
                                       (free_module k (s:I->bool)))) /\
               Z IN group_carrier(FST(trace_zero_module k (free_module k s)))
               ==> group_mul (FST(trace_zero_module k (free_module k s))) Y Z IN
                   group_carrier(FST(trace_zero_module k (free_module k s)))) /\
        (!c Y. c IN ring_carrier k /\
               Y IN group_carrier(FST(trace_zero_module k (free_module k s)))
               ==> SND(trace_zero_module k (free_module k s)) c Y IN
                   group_carrier(FST(trace_zero_module k (free_module k s))))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:K ring`;
                       `FST(trace_zero_module (k:K ring)
                            (free_module k (s:I->bool)))`;
                       `SND(trace_zero_module (k:K ring)
                            (free_module k (s:I->bool)))`]
          MODULE_SMUL) THEN
        ASM_REWRITE_TAC[PAIR];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THENL
       [USE_THEN "tr1" (fun th -> ASM_SMT_TAC[th]);
        USE_THEN "mulT" SUBST1_TAC THEN USE_THEN "tr2"
          (fun th -> ASM_SMT_TAC[th]);
        USE_THEN "smulT" SUBST1_TAC THEN USE_THEN "tr3"
          (fun th -> ASM_SMT_TAC[th])];
      ALL_TAC]) THEN
    (MP_TAC(MP (ISPECL [`k:K ring`;
                       `trace_zero_module (k:K ring)
                        (free_module k (s:I->bool))`]
                 DUAL_MODULE)
              (ASSUME `module (k:K ring)
                         (trace_zero_module k
                          (free_module k (s:I->bool)))`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "idD") (CONJUNCTS_THEN2 (LABEL_TAC "mulD")
       (LABEL_TAC "smulD")))))) THEN
    (SUBGOAL_THEN
     `module_homomorphism (k:K ring)
        (trace_zero_module k (free_module k (s:I->bool)),
         dual_module k (trace_zero_module k (free_module k s)))
        (\X. RESTRICTION
         (group_carrier(FST(trace_zero_module k (free_module k s))))
               (\Y. module_trace k (free_module k s) (X o Y)))`
    (LABEL_TAC "hom") THENL
     [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "C1" MATCH_ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`X:(I->K)->I->K`; `Y:(I->K)->I->K`] THEN
        STRIP_TAC THEN
        USE_THEN "mulD" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `Z:(I->K)->I->K` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `group_mul (FST(trace_zero_module (k:K ring)
                         (free_module k (s:I->bool))))
            X Y IN group_carrier(FST(trace_zero_module k (free_module k s)))`
        ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        USE_THEN "mulT" SUBST1_TAC THEN USE_THEN "tr2"
          (fun th -> ASM_SMT_TAC[th]);
        MAP_EVERY X_GEN_TAC [`c:K`; `X:(I->K)->I->K`] THEN STRIP_TAC THEN
        USE_THEN "smulD" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `Z:(I->K)->I->K` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `SND(trace_zero_module (k:K ring) (free_module k (s:I->bool))) c X IN
          group_carrier(FST(trace_zero_module k (free_module k s)))`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:K ring`;
                         `FST(trace_zero_module (k:K ring)
                              (free_module k (s:I->bool)))`;
                         `SND(trace_zero_module (k:K ring)
                              (free_module k (s:I->bool)))`]
            MODULE_SMUL) THEN
          ASM_SIMP_TAC[PAIR];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        USE_THEN "smulT" SUBST1_TAC THEN USE_THEN "tr3"
          (fun th -> ASM_SMT_TAC[th])];
      ALL_TAC]) THEN
    (ABBREV_TAC `ad = hom_module_action (G:H group)
                 (free_module (k:K ring) (s:I->bool))
                       (act:H->(I->K)->I->K) act`) THEN
    (SUBGOAL_THEN
     `group_module (k:K ring) (G:H group)
        (trace_zero_module k (free_module k (s:I->bool)))
        (ad:H->((I->K)->I->K)->(I->K)->I->K)`
    ASSUME_TAC THENL
     [EXPAND_TAC "ad" THEN MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
      ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE;
                   MODULE_DIMENSION_FREE_MODULE];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `(!g X. g IN group_carrier G /\
             X IN group_carrier(FST(trace_zero_module (k:K ring)
                                      (free_module k (s:I->bool))))
             ==> (ad:H->((I->K)->I->K)->(I->K)->I->K) g X IN
                 group_carrier(FST(trace_zero_module k (free_module k s)))) /\
      (!g. g IN group_carrier G
           ==> module_homomorphism k (free_module k s,free_module k s)
                 ((act:H->(I->K)->I->K) g) /\
               (!x. x IN group_carrier(FST(free_module k s))
                    ==> act g x IN group_carrier(FST(free_module k s))))`
    (LABEL_TAC "adT") THENL
     [UNDISCH_TAC
       `group_module (k:K ring) (G:H group)
          (trace_zero_module k (free_module k (s:I->bool)))
          (ad:H->((I->K)->I->K)->(I->K)->I->K)` THEN
      UNDISCH_TAC
       `group_module (k:K ring) (G:H group) (free_module k (s:I->bool))
          (act:H->(I->K)->I->K)` THEN
      REWRITE_TAC[group_module; group_action] THEN SIMP_TAC[];
      ALL_TAC]) THEN
    (LABEL_TAC "inE" (REWRITE_RULE[EXTENSION; IN_ELIM_THM]
     (CONJUNCT1(CONJUNCT2(MP
       (ISPECL [`k:K ring`; `free_module (k:K ring) (s:I->bool)`;
                `free_module (k:K ring) (s:I->bool)`] HOM_MODULE_GEN)
       (CONJ (ISPECL [`k:K ring`; `s:I->bool`] MODULE_FREE_MODULE)
             (ISPECL [`k:K ring`; `s:I->bool`] MODULE_FREE_MODULE))))))) THEN
    (SUBGOAL_THEN
     `!X. X IN group_carrier(FST(hom_module (k:K ring)
                      (free_module k (s:I->bool),free_module k s)))
          ==> module_homomorphism k (free_module k s,free_module k s) X /\
              (!x. x IN group_carrier(FST(free_module k s))
                   ==> X x IN group_carrier(FST(free_module k s)))`
    (LABEL_TAC "homE") THENL
     [GEN_TAC THEN USE_THEN "inE" (fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `module_homomorphism (k:K ring)
                     (free_module k (s:I->bool),free_module k s) X` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!g X Y. g IN group_carrier G /\
              X IN group_carrier(FST(hom_module (k:K ring)
                        (free_module k (s:I->bool),free_module k s))) /\
              Y IN group_carrier(FST(hom_module k
                                     (free_module k s,free_module k s)))
              ==> module_trace k (free_module k s)
                    ((ad:H->((I->K)->I->K)->(I->K)->I->K) g X o Y) =
                  module_trace k (free_module k s)
                    (X o ad (group_inv G g) Y)`
    (LABEL_TAC "eqv") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "ad" THEN
      REWRITE_TAC[hom_module_action] THEN ASM_SIMP_TAC[GROUP_INV_INV] THEN
      SUBGOAL_THEN
       `module_homomorphism (k:K ring)
        (free_module k (s:I->bool),free_module k s)
          (X:(I->K)->I->K) /\
        module_homomorphism k (free_module k s,free_module k s)
          (Y:(I->K)->I->K) /\
        module_homomorphism k (free_module k s,free_module k s)
          ((act:H->(I->K)->I->K) g) /\
        module_homomorphism k (free_module k s,free_module k s)
          (act (group_inv G g)) /\
        (!x. x IN group_carrier(FST(free_module k s))
             ==> Y x IN group_carrier(FST(free_module k s)) /\
                 act g x IN group_carrier(FST(free_module k s)))`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "adT" (MP_TAC o SPEC `group_inv G (g:H)` o CONJUNCT2) THEN
        USE_THEN "adT" (MP_TAC o SPEC `g:H` o CONJUNCT2) THEN
        USE_THEN "homE" (MP_TAC o SPEC `X:(I->K)->I->K`) THEN
        USE_THEN "homE" (MP_TAC o SPEC `Y:(I->K)->I->K`) THEN
        ASM_SIMP_TAC[GROUP_INV];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `module_trace (k:K ring) (free_module k (s:I->bool))
          ((act:H->(I->K)->I->K) g o
           ((X:(I->K)->I->K) o act (group_inv G g) o (Y:(I->K)->I->K)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_TRACE_EQ THEN X_GEN_TAC `x:I->K` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[o_THM; RESTRICTION];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `module_trace (k:K ring) (free_module k (s:I->bool))
          (((X:(I->K)->I->K) o act (group_inv G g) o (Y:(I->K)->I->K)) o
           (act:H->(I->K)->I->K) g)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_TRACE_COMPOSE_SYM THEN EXISTS_TAC
        `b:(I->K)->bool` THEN
        ASM_SIMP_TAC[MODULE_FREE_MODULE] THEN
        REPEAT(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
               EXISTS_TAC `free_module (k:K ring) (s:I->bool)` THEN
               ASM_REWRITE_TAC[]);
        MATCH_MP_TAC MODULE_TRACE_EQ THEN X_GEN_TAC `x:I->K` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[o_THM; RESTRICTION]];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `group_monomorphism
      (FST(trace_zero_module (k:K ring) (free_module k (s:I->bool))),
       FST(dual_module k (trace_zero_module k (free_module k s))))
      (\X. RESTRICTION
       (group_carrier(FST(trace_zero_module k (free_module k s))))
             (\Y. module_trace k (free_module k s) (X o Y)))`
  (LABEL_TAC "mono") THENL
   [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [USE_THEN "hom" (MP_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `X:(I->K)->I->K` THEN STRIP_TAC THEN
    MATCH_MP_TAC TRACE_ZERO_FORM_NONDEGENERATE THEN
    EXISTS_TAC `b:(I->K)->bool` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    X_GEN_TAC `Y:(I->K)->I->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `Y:(I->K)->I->K` o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `group_id(FST(dual_module (k:K ring)
                          (trace_zero_module k
                           (free_module k (s:I->bool)))))`)) THEN
    USE_THEN "appD" (fun th -> ASM_SIMP_TAC[th; RESTRICTION]);
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_ISOMORPHISM_GEN;
              GROUP_ISOMORPHISM] THEN
  USE_THEN "hom" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:H`; `X:(I->K)->I->K`] THEN STRIP_TAC THEN
    REWRITE_TAC[hom_module_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `Y:(I->K)->I->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ad:H->((I->K)->I->K)->(I->K)->I->K) g X IN
        group_carrier(FST(trace_zero_module (k:K ring)
                            (free_module k (s:I->bool)))) /\
      ad (group_inv G g) Y IN
        group_carrier(FST(trace_zero_module k (free_module k s)))`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "adT" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]); ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "inT" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    USE_THEN "tr3" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN USE_THEN "eqv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "mono" (MP_TAC o REWRITE_RULE[group_monomorphism]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "mono" (MP_TAC o CONJUNCT2 o REWRITE_RULE[group_monomorphism]) THEN
    REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:K ring`; `s:I->bool`]
         MODULE_DIMENSION_TRACE_ZERO_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `trace_zero_module (k:K ring) (free_module k (s:I->bool))`]
    MODULE_DIMENSION_DUAL_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `trace_zero_module (k:K ring) (free_module k (s:I->bool))`]
    CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `dual_module (k:K ring)
                    (trace_zero_module k (free_module k (s:I->bool)))`]
    CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "C1" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `CARD(group_carrier(FST(trace_zero_module (k:K ring)
                             (free_module k (s:I->bool)))))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [USE_THEN "mono" (MP_TAC o CONJUNCT2 o REWRITE_RULE[group_monomorphism]) THEN
    REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Invariants of the dual twist (B2). A trace-zero endomorphism X of k^2     *)
(* satisfies X o X = d 1 for some d (TRACE_ZERO_SQUARE_2, Cayley-Hamilton in *)
(* coordinates). If X o rb(g) = chi(g) (rb(g) o X) for all g, with chi a     *)
(* character into the units of k and rb absolutely irreducible on G and on   *)
(* every subgroup of index 2, then X = 0 (TRACE_ZERO_TWIST_ZERO_2):          *)
(* conjugating X^2 gives d = chi(g)^2 d; if d = 0, ker X is a G-submodule,   *)
(* so X = 0 by irreducibility; if d <> 0, chi^2 = 1, so u = ker chi is G or  *)
(* has exactly two cosets, and X commutes with rb on u, so it is a scalar of *)
(* trace 0, hence 0 as 2 is a unit. So the chi-twisted invariants of ad^0    *)
(* are {0} (GROUP_INVARIANTS_TRACE_ZERO_TWIST_2), and through B1 so are the  *)
(* invariants of Ms (GROUP_INVARIANTS_DUAL_TWIST_TRIVIAL).                   *)
(* ------------------------------------------------------------------------- *)

let TRACE_ZERO_SQUARE_2 = prove
 (`!(k:K ring) (X:(num->K)->num->K).
        field k /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) X /\
        module_trace k (free_module k {i:num | i < 2}) X = ring_0 k
        ==> ?c. c IN ring_carrier k /\
                !v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
                    ==> X(X v) = SND(free_module k {i | i < 2}) c v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
         ==> (X:(num->K)->num->K) x IN
             group_carrier(FST(free_module k {i:num | i < 2}))) /\
    (!x i. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
           i < 2 ==> x i IN ring_carrier k) /\
    free_module_basis k {i:num | i < 2} 0 IN
    group_carrier(FST(free_module k {i:num | i < 2})) /\
    free_module_basis k {i:num | i < 2} 1 IN
    group_carrier(FST(free_module k {i:num | i < 2}))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
      MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
      MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x j. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
          j < 2
          ==> (X:(num->K)->num->K) x j =
              ring_add k
               (ring_mul k (x 0) (X (free_module_basis k {i:num | i < 2} 0) j))
               (ring_mul k (x 1) (X (free_module_basis k {i:num | i < 2} 1) j))`
  (LABEL_TAC "coord") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `X:(num->K)->num->K`;
                   `x:num->K`; `j:num`]
      FREE_MODULE_ENDOMORPHISM_COORDINATE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
      `\i:num. ring_mul k ((x:num->K) i)
         ((X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) j)`]
      RING_SUM_LT_2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k
     ((X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
     (X (free_module_basis k {i:num | i < 2} 1) 1) = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `X:(num->K)->num->K`]
      FREE_MODULE_TRACE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `\i:num. (X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) i`]
      RING_SUM_LT_2) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`]; DISCH_THEN SUBST1_TAC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 /\ j < 2
          ==> (X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) j IN
              ring_carrier k`
  (LABEL_TAC "memX") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 0 \/ i = 1` MP_TAC THENL
     [ASM_ARITH_TAC; STRIP_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_add k
     (ring_mul k
       ((X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
                 (X (free_module_basis k {i:num | i < 2} 0) 0))
     (ring_mul k (X (free_module_basis k {i:num | i < 2} 1) 0)
                 (X (free_module_basis k {i:num | i < 2} 0) 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THEN USE_THEN "memX" MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(X:(num->K)->num->K) v IN group_carrier(FST(free_module k {i:num | i < 2}))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:num->K) 0 IN ring_carrier k /\ v 1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    UNDISCH_TAC
     `(v:num->K) IN group_carrier(FST(free_module k {i:num | i < 2}))` THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{i:num | i < 2}` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(X:(num->K)->num->K) (X v) IN
      group_carrier(FST(free_module k {i:num | i < 2}))`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; IN]];
    REWRITE_TAC[FREE_MODULE; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[FREE_MODULE; RESTRICTION; IN_ELIM_THM] THEN
  USE_THEN "coord" (MP_TAC o SPECL [`(X:(num->K)->num->K) v`; `j:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "coord" (MP_TAC o SPECL [`v:num->K`; `0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "coord" (MP_TAC o SPECL [`v:num->K`; `1`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "coord" (K ALL_TAC) THEN
  SUBGOAL_THEN `j = 0 \/ j = 1` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)] THEN
  FIRST
   [MATCH_MP_TAC(RING_RULE
     `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
      d IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
      ring_add r a d = ring_0 r
      ==> ring_add r
           (ring_mul r (ring_add r (ring_mul r x a) (ring_mul r y b)) a)
           (ring_mul r (ring_add r (ring_mul r x c) (ring_mul r y d)) b) =
          ring_mul r (ring_add r (ring_mul r a a) (ring_mul r b c)) x`);
    MATCH_MP_TAC(RING_RULE
     `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
      d IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
      ring_add r a d = ring_0 r
      ==> ring_add r
           (ring_mul r (ring_add r (ring_mul r x a) (ring_mul r y b)) c)
           (ring_mul r (ring_add r (ring_mul r x c) (ring_mul r y d)) d) =
          ring_mul r (ring_add r (ring_mul r a a) (ring_mul r b c)) y`)] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  USE_THEN "memX" MATCH_MP_TAC THEN ARITH_TAC);;

let TRACE_ZERO_TWIST_ZERO_2 = prove
 (`!(G:H group) (k:K ring) rb (chi:H->K) (X:(num->K)->num->K).
        field k /\ ~(ring_char k divides 2) /\
        group_homomorphism(G,unit_group k) chi /\
        absolutely_irreducible_group_module k G
          (free_module k {i:num | i < 2}) rb /\
        (!u. u subgroup_of G /\
             {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2
             ==> absolutely_irreducible_group_module k (subgroup_generated G u)
                   (free_module k {i:num | i < 2}) rb) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) X /\
        module_trace k (free_module k {i:num | i < 2}) X = ring_0 k /\
        (!g x. g IN group_carrier G /\
               x IN group_carrier(FST(free_module k {i:num | i < 2}))
               ==> X(rb g x) =
                   SND(free_module k {i | i < 2}) (chi g) (rb g (X x)))
        ==> !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
                ==> X x = group_id(FST(free_module k {i | i < 2}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier G
         ==> (chi:H->K) g IN ring_carrier k /\ ~(chi g = ring_0 k)) /\
    (!g h. g IN group_carrier G /\ h IN group_carrier G
           ==> chi(group_mul G g h) = ring_mul k (chi g) (chi h)) /\
    (!g. g IN group_carrier G ==> chi(group_inv G g) = ring_inv k (chi g)) /\
    chi(group_id G) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G (free_module k {i:num | i < 2}) (rb:H->(num->K)->num->K)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[absolutely_irreducible_group_module]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
         ==> (X:(num->K)->num->K) x IN
             group_carrier(FST(free_module k {i:num | i < 2}))) /\
    (!a x. a IN ring_carrier k /\
           x IN group_carrier(FST(free_module k {i:num | i < 2}))
           ==> X(SND(free_module k {i | i < 2}) a x) =
               SND(free_module k {i | i < 2}) a (X x)) /\
    (!a x. a IN ring_carrier k /\
           x IN group_carrier(FST(free_module k {i:num | i < 2}))
           ==> SND(free_module k {i | i < 2}) a x IN
               group_carrier(FST(free_module k {i:num | i < 2}))) /\
    X(group_id(FST(free_module k {i:num | i < 2}))) =
    group_id(FST(free_module k {i:num | i < 2}))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`]
      MODULE_SMUL_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      (X:(num->K)->num->K)` THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
             FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u subgroup_of G /\
        absolutely_irreducible_group_module k (subgroup_generated G u)
          (free_module k {i:num | i < 2}) rb /\
        (!h. h IN u ==> (chi:H->K) h = ring_1 k)
        ==> !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
                ==> (X:(num->K)->num->K) x =
                    group_id(FST(free_module k {i | i < 2}))`
  (LABEL_TAC "scal") THENL
   [X_GEN_TAC `u:H->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `finitely_generated_module k (free_module (k:K ring) {i:num | i < 2})`
    ASSUME_TAC THENL
     [SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `subgroup_generated G (u:H->bool)`;
                   `FST(free_module (k:K ring) {i:num | i < 2})`;
                   `SND(free_module (k:K ring) {i:num | i < 2})`;
                   `rb:H->(num->K)->num->K`]
      ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(MP_TAC o SPEC `X:(num->K)->num->K` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_module_homomorphism; PAIR] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      MAP_EVERY X_GEN_TAC [`h:H`; `y:num->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL_GEN
        (ISPECL [`k:K ring`; `{i:num | i < 2}`] MODULE_FREE_MODULE)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `c = ring_0 (k:K ring)` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN
       `free_module_basis k {i:num | i < 2} 0 IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
        free_module_basis k {i:num | i < 2} 1 IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_add k (c:K) c = ring_0 k` MP_TAC THENL
       [UNDISCH_TAC
         `module_trace k (free_module k {i:num | i < 2})
            (X:(num->K)->num->K) = ring_0 k` THEN
        MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `X:(num->K)->num->K`]
          FREE_MODULE_TRACE) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL];
          DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`k:K ring`;
          `\i:num. (X:(num->K)->num->K)
                     (free_module_basis k {i:num | i < 2} i) i`]
          RING_SUM_LT_2) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[] THEN
          REWRITE_TAC[FREE_MODULE; RESTRICTION; free_module_basis;
                      IN_ELIM_THM] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[RING_MUL_RID];
          DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[] THEN
        REWRITE_TAC[FREE_MODULE; RESTRICTION; free_module_basis;
                    IN_ELIM_THM] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[RING_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_add k c c = ring_mul k (ring_of_num k 2) (c:K)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(c:K) IN ring_carrier k` THEN
        MATCH_ACCEPT_TAC(RING_RULE
         `(c:A) IN ring_carrier r
          ==> ring_add r c c = ring_mul r (ring_of_num r 2) c`);
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM; RING_OF_NUM_EQ_0];
      X_GEN_TAC `y:num->K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
        `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_0_SMUL)) THEN
      REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier G /\
          z IN group_carrier(FST(free_module k {i:num | i < 2}))
          ==> (X:(num->K)->num->K) (X (rb g z)) =
              SND(free_module k {i:num | i < 2}) ((chi:H->K) g)
               (SND(free_module k {i:num | i < 2}) (chi g)
                 (rb g (X (X z))))`
  (LABEL_TAC "E1b") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `X:(num->K)->num->K`] TRACE_ZERO_SQUARE_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:K`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sq"))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> d = ring_mul k (ring_mul k ((chi:H->K) g) (chi g)) d`
  (LABEL_TAC "E2") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `free_module_basis k {i:num | i < 2} 0 IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
      free_module_basis k {i:num | i < 2} 0 0 = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
        REWRITE_TAC[free_module_basis; RESTRICTION; IN_ELIM_THM] THEN
        CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ABBREV_TAC `y = free_module_basis (k:K ring) {i:num | i < 2} 0` THEN
    ABBREV_TAC `x = (rb:H->(num->K)->num->K) (group_inv G g) y` THEN
    SUBGOAL_THEN
     `(x:num->K) IN group_carrier(FST(free_module k {i:num | i < 2})) /\
      (rb:H->(num->K)->num->K) g x = y`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(rb:H->(num->K)->num->K) (group_mul G g (group_inv G g)) y =
        rb g (rb (group_inv G g) y)`
      (SUBST1_TAC o SYM) THENL
       [ASM_SIMP_TAC[GROUP_INV]; ASM_SIMP_TAC[GROUP_MUL_RINV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(free_module k {i:num | i < 2}) d y =
      SND(free_module k {i:num | i < 2}) ((chi:H->K) g)
       (SND(free_module k {i:num | i < 2}) (chi g)
         (SND(free_module k {i:num | i < 2}) d y))`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(X:(num->K)->num->K) (X ((rb:H->(num->K)->num->K) g x))` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        USE_THEN "sq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "E1b" (MP_TAC o SPECL [`g:H`; `x:num->K`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "sq" (fun th -> ASM_SIMP_TAC[th])];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
    REWRITE_TAC[FREE_MODULE; RESTRICTION; IN_ELIM_THM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_ASSOC; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k (free_module (k:K ring) {i:num | i < 2})`
  ASSUME_TAC THENL
   [SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `d = ring_0 (k:K ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                   `FST(free_module (k:K ring) {i:num | i < 2})`;
                   `SND(free_module (k:K ring) {i:num | i < 2})`;
                   `rb:H->(num->K)->num->K`]
      ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[irreducible_group_module] THEN
    DISCH_THEN(MP_TAC o SPEC
     `group_kernel (FST(free_module (k:K ring) {i:num | i < 2}),
                    FST(free_module k {i:num | i < 2})) (X:(num->K)->num->K)` o
     CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
       [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
          `SND(free_module (k:K ring) {i:num | i < 2})`;
          `FST(free_module (k:K ring) {i:num | i < 2})`;
          `SND(free_module (k:K ring) {i:num | i < 2})`;
          `X:(num->K)->num->K`] SUBMODULE_GROUP_KERNEL)) THEN
        ASM_REWRITE_TAC[MODULE_FREE_MODULE];
        REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
          `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL_ID)) THEN
        ASM_SIMP_TAC[MODULE_FREE_MODULE]];
      ALL_TAC] THEN
    REWRITE_TAC[group_kernel] THEN STRIP_TAC THEN
    X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THENL
     [DISCH_THEN(MP_TAC o SPEC `(X:(num->K)->num->K) x`) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
        `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_0_SMUL)) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE];
      DISCH_THEN(MP_TAC o SPEC `x:num->K`) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_mul k ((chi:H->K) g) (chi g) = ring_1 k`
  (LABEL_TAC "sq1") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `d:K`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_1; RING_MUL_LID] THEN
    USE_THEN "E2" (fun th -> ASM_SIMP_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (chi:H->K) g = ring_1 k \/ chi g = ring_neg k (ring_1 k)`
  (LABEL_TAC "pm") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `ring_sub k ((chi:H->K) g) (ring_1 k)`;
                   `ring_sub k ((chi:H->K) g) (ring_neg k (ring_1 k))`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_NEG; RING_1;
                 RING_SUB_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `(x:A) IN ring_carrier r /\ ring_mul r x x = ring_1 r
      ==> ring_mul r (ring_sub r x (ring_1 r))
                     (ring_sub r x (ring_neg r (ring_1 r))) = ring_0 r`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `!g. g IN group_carrier G ==> (chi:H->K) g = ring_1 k` THENL
   [USE_THEN "scal" MATCH_MP_TAC THEN EXISTS_TAC `group_carrier G:H->bool` THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g0:H` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN `(chi:H->K) g0 = ring_neg k (ring_1 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u = group_kernel (G,unit_group k) (chi:H->K)` THEN
  SUBGOAL_THEN
   `u subgroup_of (G:H group) /\
    (!g. g IN u <=> g IN group_carrier G /\ (chi:H->K) g = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[group_kernel; UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  USE_THEN "scal" MATCH_MP_TAC THEN EXISTS_TAC `u:H->bool` THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_neg k (ring_1 k)) = ring_neg k (ring_1 (k:K ring)) /\
    ring_mul k (ring_neg k (ring_1 k)) (ring_neg k (ring_1 k)) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC(RING_RULE
       `ring_mul r (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)) =
        ring_1 (r:A ring)`);
      DISCH_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_NEG; RING_1]];
    ALL_TAC] THEN
  CONV_TAC HAS_SIZE_CONV THEN
  MAP_EVERY EXISTS_TAC [`u:H->bool`; `left_coset G (g0:H) u`] THEN
  CONJ_TAC THENL
   [CONV_TAC(RAND_CONV SYM_CONV) THEN ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `s:H->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:H` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "pm" (fun th -> DISJ_CASES_TAC(MP (SPEC `g:H` th)
      (ASSUME `(g:H) IN group_carrier G`))) THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP];
      DISJ2_TAC THEN ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_INV; GROUP_MUL]];
    STRIP_TAC THENL
     [EXISTS_TAC `group_id G:H` THEN REWRITE_TAC[GROUP_ID] THEN
      CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP; GROUP_ID];
      EXISTS_TAC `g0:H` THEN ASM_REWRITE_TAC[]]]);;

let GROUP_INVARIANTS_TRACE_ZERO_TWIST_2 = prove
 (`!(G:H group) (k:K ring) rb (chi:H->K).
        field k /\ ~(ring_char k divides 2) /\
        group_homomorphism(G,unit_group k) chi /\
        absolutely_irreducible_group_module k G
          (free_module k {i:num | i < 2}) rb /\
        (!u. u subgroup_of G /\
             {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2
             ==> absolutely_irreducible_group_module k (subgroup_generated G u)
                   (free_module k {i:num | i < 2}) rb)
        ==> group_invariants G
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (\g X. SND(trace_zero_module k (free_module k {i:num | i < 2}))
                      (chi g)
                      (hom_module_action G (free_module k {i:num | i < 2})
                         rb rb g X)) =
            {group_id(FST(trace_zero_module k
                            (free_module k {i:num | i < 2})))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module k G (free_module k {i:num | i < 2}) (rb:H->(num->K)->num->K)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[absolutely_irreducible_group_module]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ABBREV_TAC
   `b = IMAGE (free_module_basis (k:K ring) {i:num | i < 2})
              {i:num | i < 2}` THEN
  SUBGOAL_THEN
   `FINITE(b:(num->K)->bool) /\
    module_basis k (free_module k {i:num | i < 2}) b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_FREE_MODULE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `b:(num->K)->bool`] TRACE_ZERO_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
      (\x. group_id(FST(free_module k {i:num | i < 2}))) IN
    EXTENSIONAL (group_carrier(FST(free_module k {i:num | i < 2}))) /\
    module_homomorphism k
     (free_module k {i:num | i < 2},free_module k {i:num | i < 2})
     (RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
        (\x. group_id(FST(free_module k {i:num | i < 2})))) /\
    module_trace k (free_module k {i:num | i < 2})
     (RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
        (\x. group_id(FST(free_module k {i:num | i < 2})))) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `FST(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`
     GROUP_ID) THEN
    ASM_REWRITE_TAC[HOM_MODULE_ID; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_invariants; HOM_MODULE_ID] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `X:(num->K)->num->K` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "inv")) THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->(num->K)->num->K`;
                   `chi:H->K`; `X:(num->K)->num->K`]
      TRACE_ZERO_TWIST_ZERO_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`g:H`; `y:num->K`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(rb:H->(num->K)->num->K) (group_inv G g) (rb g y) = y`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(rb:H->(num->K)->num->K) (group_mul G (group_inv G g) g) y =
          rb (group_inv G g) (rb g y)`
        (SUBST1_TAC o SYM) THENL
         [ASM_SIMP_TAC[GROUP_INV]; ASM_SIMP_TAC[GROUP_MUL_LINV]];
        ALL_TAC] THEN
      USE_THEN "inv" (MP_TAC o SPEC `g:H`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o C AP_THM `(rb:H->(num->K)->num->K) g y`) THEN
      REWRITE_TAC[hom_module_action; RESTRICTION] THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:num->K` THEN
    DISCH_TAC THEN REWRITE_TAC[hom_module_action; RESTRICTION] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
      `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL_ID)) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
    ASM_SIMP_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM; RING_UNIT_IN_CARRIER]]);;

let GROUP_INVARIANTS_DUAL_TWIST_TRIVIAL = prove
 (`!(G:H group) (k:K ring) rb (chi:H->K).
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
        group_homomorphism(G,unit_group k) chi /\
        absolutely_irreducible_group_module k G
          (free_module k {i:num | i < 2}) rb /\
        (!u. u subgroup_of G /\
             {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2
             ==> absolutely_irreducible_group_module k (subgroup_generated G u)
                   (free_module k {i:num | i < 2}) rb)
        ==> group_invariants G
              (dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2})))
              (hom_module_action G
                 (trace_zero_module k (free_module k {i:num | i < 2}))
                 (hom_module_action G (free_module k {i:num | i < 2}) rb rb)
                 (\g. ring_mul k (chi g))) =
            {group_id(FST(dual_module k
               (trace_zero_module k (free_module k {i:num | i < 2}))))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module k G (free_module k {i:num | i < 2})
      (rb:H->(num->K)->num->K) /\
    (!g. g IN group_carrier G ==> (chi:H->K) g IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[absolutely_irreducible_group_module];
      UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      SIMP_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G (trace_zero_module k (free_module k {i:num | i < 2}))
      (hom_module_action G (free_module k {i:num | i < 2})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT;
                 MODULE_DIMENSION_FREE_MODULE; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> can (find_term (fun t -> name_of t = "trace_zero_module"))
                       (concl th))) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `{i:num | i < 2}`;
                 `rb:H->(num->K)->num->K`; `chi:H->K`]
    DUAL_MODULE_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_ISOMORPHISM_GEN;
              GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "equiv"))
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ghom")
      (CONJUNCTS_THEN2 (LABEL_TAC "img") (LABEL_TAC "inj"))))) THEN
  MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `chi:H->K`] GROUP_INVARIANTS_TRACE_ZERO_TWIST_2) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(LABEL_TAC "B2a") THEN
  X_GEN_TAC `y:((num->K)->num->K)->K` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yinv")) THEN
    USE_THEN "img" (MP_TAC o SPEC `y:((num->K)->num->K)->K` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `X = group_id(FST(trace_zero_module (k:K ring)
            (free_module k {i:num | i < 2})))`
    SUBST1_TAC THENL
     [REMOVE_THEN "B2a" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN (ASSUME
         `module (k:K ring)
            (trace_zero_module k (free_module k {i:num | i < 2}))`))
        THEN ASM_SIMP_TAC[];
        USE_THEN "equiv" (MP_TAC o SPECL [`g:H`; `X:(num->K)->num->K`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "yinv" (MP_TAC o SPEC `g:H`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
      USE_THEN "ghom" (fun th -> REWRITE_TAC[BETA_RULE(CONJUNCT1(CONJUNCT2
          (GEN_REWRITE_RULE I [group_homomorphism] th)))])];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    USE_THEN "ghom" (fun th -> REWRITE_TAC[GSYM(BETA_RULE(CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [group_homomorphism] th))))]) THEN
    USE_THEN "B2a" (MP_TAC o SPEC
     `group_id(FST(trace_zero_module (k:K ring)
        (free_module k {i:num | i < 2})))`) THEN
    REWRITE_TAC[GROUP_ID] THEN DISCH_THEN(MP_TAC o SPEC `g:H`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "equiv" (MP_TAC o SPECL [`g:H`;
     `group_id(FST(trace_zero_module (k:K ring)
        (free_module k {i:num | i < 2})))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The hypothesis at p = 3. matrix_action is injective on matrices           *)
(* (MATRIX_ACTION_INJECTIVE). If r(g) = ring_matrix_map phi (r0 g) for a     *)
(* ring monomorphism phi from a finite field f and a homomorphism r0 into    *)
(* GL_N(f), then the image of G under matrix_action k r is in bijection with *)
(* the subgroup r0(G) of GL_N(f), so its size divides |GL_N(f)|              *)
(* (MATRIX_ACTION_BASE_CHANGE_IMAGE_CARD, by Lagrange). For N = 2 and |f| =  *)
(* 3 that is 48, so 9 does not divide the size of the image                  *)
(* (MATRIX_ACTION_BASE_CHANGE_F3_IMAGE_NOT_9).                               *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_INJECTIVE = prove
 (`!(a:A ring) (r:H->A^N^N) g h.
        ring_matrix a (r g) /\ ring_matrix a (r h) /\
        matrix_action a r g = matrix_action a r h
        ==> r g = r h`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `i - 1` o
    C AP_THM `\l:num. if l = j - 1 then ring_1 a else ring_0(a:A ring)`) THEN
  ASM_SIMP_TAC[MATRIX_ACTION_COMPONENT; ARITH_RULE
   `1 <= i /\ i <= n ==> i - 1 < n`] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= i ==> i - 1 + 1 = i`] THEN
  SUBGOAL_THEN
   `!(m:A^N^N). ring_matrix a m
        ==> ring_sum a (1..dimindex(:N))
             (\l. ring_mul a (m$i$l)
                    (if l - 1 = j - 1 then ring_1 a else ring_0 a)) =
            m$i$j`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum a (1..dimindex(:N)) (\l. if l = j then (m:A^N^N)$i$j
                                      else ring_0 a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE
                 `1 <= l /\ 1 <= j ==> (l - 1 = j - 1 <=> l = j)`] THEN
    COND_CASES_TAC THEN
    ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; ring_matrix];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[ring_matrix]]);;

let MATRIX_ACTION_BASE_CHANGE_IMAGE_CARD = prove
 (`!(G:H group) (f:F ring) (k:K ring) (emb:F->K) (r0:H->F^N^N) (r:H->K^N^N).
        FINITE(ring_carrier f) /\ ring_monomorphism(f,k) emb /\
        group_homomorphism(G,general_linear_group f) r0 /\
        (!g. g IN group_carrier G ==> r g = ring_matrix_map emb (r0 g))
        ==> CARD(IMAGE (matrix_action k r) (group_carrier G)) divides
            CARD(group_carrier(general_linear_group f:(F^N^N)group))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (matrix_action (k:K ring) (r:H->K^N^N)) (group_carrier G) =
    IMAGE (matrix_action k (ring_matrix_map (emb:F->K)))
          (IMAGE (r0:H->F^N^N) (group_carrier G))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:C. x IN s ==> (f:C->D) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; FUN_EQ_THM; matrix_action] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (r0:H->F^N^N) (group_carrier G) SUBSET
    group_carrier(general_linear_group f)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[group_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(general_linear_group f:(F^N^N)group))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (matrix_action (k:K ring) (ring_matrix_map (emb:F->K)))
               (IMAGE (r0:H->F^N^N) (group_carrier G))) =
    CARD(IMAGE r0 (group_carrier G))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[FINITE_SUBSET]] THEN
    MAP_EVERY X_GEN_TAC [`m1:F^N^N`; `m2:F^N^N`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix f (m1:F^N^N) /\ ring_matrix f (m2:F^N^N)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(m1:F^N^N) IN group_carrier(general_linear_group f) /\
        (m2:F^N^N) IN group_carrier(general_linear_group f)`
      MP_TAC THENL
       [ASM SET_TAC[]; SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
      ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:K`,`:B`] RING_MATRIX_MAP_INJECTIVE) THEN
    MAP_EVERY EXISTS_TAC [`f:F ring`; `k:K ring`; `emb:F->K`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MATRIX_ACTION_INJECTIVE THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_MATRIX_MAP; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC LAGRANGE_THEOREM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]);;

let MATRIX_ACTION_BASE_CHANGE_F3_IMAGE_NOT_9 = prove
 (`!(G:H group) (f:F ring) (k:K ring) (emb:F->K) (r0:H->F^2^2) (r:H->K^2^2).
        field f /\ ring_carrier f HAS_SIZE 3 /\ ring_monomorphism(f,k) emb /\
        group_homomorphism(G,general_linear_group f) r0 /\
        (!g. g IN group_carrier G ==> r g = ring_matrix_map emb (r0 g))
        ==> ~(9 divides CARD(IMAGE (matrix_action k r) (group_carrier G)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `f:F ring`; `k:K ring`; `emb:F->K`;
                 `r0:H->F^2^2`; `r:H->K^2^2`]
    MATRIX_ACTION_BASE_CHANGE_IMAGE_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `f:F ring`
         (INST_TYPE [`:2`,`:N`] HAS_SIZE_GENERAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[HAS_SIZE; DIMINDEX_2] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`; SET_RULE
   `{i:num | i = a \/ i = b} = {a,b}`] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[DIVIDES_TRANS; DIVIDES_CONV `9 divides 48`]);;

(* ------------------------------------------------------------------------- *)
(* Characters on a conjugate of SL_2 (for B3). The powers of the unipotent   *)
(* matrices are explicit (GENERAL_LINEAR_GROUP_POW_MAT2_UNIPOTENT), so in    *)
(* characteristic p > 0 they have order dividing p. A character chi of H <=  *)
(* GL_2(k) with chi^(p-1) = 1 is therefore trivial on the conjugates g U(x)  *)
(* g^-1 and g L(x) g^-1 of the unipotents with entries in a subfield s,      *)
(* hence on all of g SL_2(s) g^-1 inside H                                   *)
(* (GENERAL_LINEAR_GROUP_CHARACTER_SL2_TRIVIAL): a matrix of determinant 1   *)
(* is a product U L U when its lower left entry is nonzero (dickson.ml's     *)
(* RING_MAT2_UPPER_LOWER_UPPER), and otherwise becomes one after             *)
(* multiplication by L(1). In Dickson's second case (SL_2(s) conjugated into *)
(* H, and H inside g k^x GL_2(s) g^-1) every h has h^2 = z (g S g^-1) with z *)
(* a scalar matrix in H and S in SL_2(s) (S = det(M)^-1 M^2), so if chi is   *)
(* also trivial on the scalars of H, then chi(h)^2 = 1                       *)
(* (GENERAL_LINEAR_GROUP_CHARACTER_SQUARE_SL2; RING_MATRIX_SCALAR_MAT2       *)
(* writes scalar matrices as mat2).                                          *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_POW_MAT2_UNIPOTENT = prove
 (`!(k:K ring) x n.
        x IN ring_carrier k
        ==> group_pow (general_linear_group k)
              (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k)) n =
            ring_mat2 (ring_1 k) (ring_mul k (ring_of_num k n) x)
                      (ring_0 k) (ring_1 k) /\
            group_pow (general_linear_group k)
              (ring_mat2 (ring_1 k) (ring_0 k) x (ring_1 k)) n =
            ring_mat2 (ring_1 k) (ring_0 k)
                      (ring_mul k (ring_of_num k n) x) (ring_1 k)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_IMP_FORALL_THM] THEN
  INDUCT_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
               ring_of_num; RING_MUL_LZERO] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_OF_NUM;
               RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let GENERAL_LINEAR_GROUP_CHARACTER_SL2_TRIVIAL = prove
 (`!(k:K ring) (H:K^2^2->bool) (chi:K^2^2->K) s g.
        ~(ring_char k = 0) /\ s subfield_of k /\
        H subgroup_of general_linear_group k /\
        g IN group_carrier(general_linear_group k) /\
        (!a b c d. a IN s /\ b IN s /\ c IN s /\ d IN s /\
                   ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k
                   ==> ring_matrix_mul k g
                        (ring_matrix_mul k (ring_mat2 a b c d)
                          (ring_matrix_inv k g)) IN H) /\
        group_homomorphism
          (subgroup_generated (general_linear_group k) H,unit_group k) chi /\
        (!h. h IN H ==> ring_pow k (chi h) (ring_char k - 1) = ring_1 k)
        ==> !a b c d. a IN s /\ b IN s /\ c IN s /\ d IN s /\
                      ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k
                      ==> chi(ring_matrix_mul k g
                               (ring_matrix_mul k (ring_mat2 a b c d)
                                 (ring_matrix_inv k g))) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:K. x IN s ==> x IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN `ring_0 k IN (s:K->bool) /\ ring_1 k IN s` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[IN_SUBRING_0; IN_SUBRING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h1 h2. h1 IN H /\ h2 IN H
             ==> (chi:K^2^2->K)(ring_matrix_mul k h1 h2) =
                 ring_mul k (chi h1) (chi h2)) /\
    (!h. h IN H ==> chi h IN ring_carrier k) /\
    chi(ring_matrix_1 k) = ring_1 k /\
    (!h n. h IN H ==> chi(group_pow (general_linear_group k) h n) =
                      ring_pow k (chi h) n)`
  (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pow")))) THENL
   [UNDISCH_TAC `group_homomorphism
      (subgroup_generated (general_linear_group k) H,unit_group k)
      (chi:K^2^2->K)` THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
        MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
    ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP;
                 UNIT_GROUP; UNIT_GROUP_POW; GROUP_POW_SUBGROUP_GENERATED;
                 SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M:K^2^2. ring_matrix_mul k g (ring_matrix_mul k M (ring_matrix_inv k g)) =
              group_conjugation (general_linear_group k) g M`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!A B. A IN group_carrier(general_linear_group k) /\
           B IN group_carrier(general_linear_group k)
           ==> group_conjugation (general_linear_group k) g
                 (ring_matrix_mul k A B) =
               ring_matrix_mul k
                 (group_conjugation (general_linear_group k) g A)
                 (group_conjugation (general_linear_group k) g B)) /\
    (!A n. A IN group_carrier(general_linear_group k)
           ==> group_pow (general_linear_group k)
                 (group_conjugation (general_linear_group k) g A) n =
               group_conjugation (general_linear_group k) g
                 (group_pow (general_linear_group k) A n)) /\
    group_conjugation (general_linear_group k) (g:K^2^2) (ring_matrix_1 k) =
    ring_matrix_1 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group(k:K ring):(K^2^2)group`; `g:K^2^2`]
      GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
    REWRITE_TAC[group_homomorphism; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!A B. A IN group_carrier(general_linear_group k) /\
           B IN group_carrier(general_linear_group k)
           ==> ring_matrix_mul k A B IN
               group_carrier(general_linear_group(k:K ring):(K^2^2)group)) /\
    (!A B. A IN H /\ B IN H ==> ring_matrix_mul k A B IN (H:K^2^2->bool))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    ASM_MESON_TAC[GROUP_MUL; IN_SUBGROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k) IN
            group_carrier(general_linear_group k) /\
            ring_mat2 (ring_1 k) (ring_0 k) x (ring_1 k) IN
            group_carrier(general_linear_group k) /\
            group_conjugation (general_linear_group k) g
              (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k)) IN H /\
            group_conjugation (general_linear_group k) g
              (ring_mat2 (ring_1 k) (ring_0 k) x (ring_1 k)) IN
            (H:K^2^2->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB_RZERO;
                 RING_UNIT_1] THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO;
                 RING_MUL_LZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:K. y IN ring_carrier(k:K ring) /\
        ring_pow k y (ring_char k) = ring_1 k /\
        ring_pow k y (ring_char k - 1) = ring_1 k
        ==> y = ring_1 k`
  (LABEL_TAC "pw") THENL
   [UNDISCH_TAC `~(ring_char(k:K ring) = 0)` THEN
    SPEC_TAC(`ring_char(k:K ring)`,`n:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; SUC_SUB1; ring_pow] THEN
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. M IN group_carrier(general_linear_group k) /\
        group_conjugation (general_linear_group k) g M IN H /\
        group_pow (general_linear_group k) M (ring_char k) = ring_matrix_1 k
        ==> (chi:K^2^2->K)(group_conjugation (general_linear_group k) g M) =
            ring_1 k`
  (LABEL_TAC "P") THENL
   [X_GEN_TAC `M:K^2^2` THEN STRIP_TAC THEN
    REMOVE_THEN "pw" MATCH_MP_TAC THEN
    REMOVE_THEN "pow" (MP_TAC o SPECL
      [`group_conjugation (general_linear_group k) (g:K^2^2) M`;
       `ring_char(k:K ring)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "pw" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> (chi:K^2^2->K)(group_conjugation (general_linear_group k) g
              (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k))) = ring_1 k /\
            chi(group_conjugation (general_linear_group k) g
              (ring_mat2 (ring_1 k) (ring_0 k) x (ring_1 k))) = ring_1 k`
  (LABEL_TAC "U") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "P" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_POW_MAT2_UNIPOTENT; RING_OF_NUM_CHAR;
                 RING_MUL_LZERO; GSYM RING_MATRIX_1_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d. a IN s /\ b IN s /\ c IN s /\ d IN s /\ ~(c = ring_0 k) /\
              ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k
              ==> (chi:K^2^2->K)(group_conjugation (general_linear_group k) g
                     (ring_mat2 a b c d)) = ring_1 k`
  (LABEL_TAC "nz") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `s:K->bool`; `c:K`] IN_SUBFIELD_LINV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `a:K`; `b:K`; `c:K`; `d:K`; `ring_inv k c:K`]
      RING_MAT2_UPPER_LOWER_UPPER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k a (ring_1 k)) (ring_inv k c) IN s /\
      ring_mul k (ring_sub k d (ring_1 k)) (ring_inv k c) IN (s:K->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `b:K`; `c:K`; `d:K`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `c:K = ring_0 k` THENL
   [ALL_TAC; USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(a:K) IN ring_carrier k /\ b IN ring_carrier k /\ d IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:K = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `ring_sub k (ring_mul k a d) (ring_mul k b (ring_0 k)) =
      ring_1(k:K ring)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_RZERO; RING_0] THEN
    ASM_MESON_TAC[SUBFIELD_OF_IMP_10];
    ALL_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPECL [`a:K`; `b:K`; `a:K`; `ring_add k b d:K`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r (ring_mul r a d) (ring_mul r b (ring_0 r)) = ring_1 r
        ==> ring_sub r (ring_mul r a (ring_add r b d)) (ring_mul r b a) =
            ring_1 r`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a:K) b a (ring_add k b d) =
    ring_matrix_mul k (ring_mat2 (ring_1 k) (ring_0 k) (ring_1 k) (ring_1 k))
                      (ring_mat2 a b (ring_0 k) d)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ;
                 RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_ADD_RZERO; RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 a b (ring_0 k) d IN group_carrier(general_linear_group k) /\
    group_conjugation (general_linear_group k) g
      (ring_mat2 a b (ring_0 k) d) IN (H:K^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID]);;

let RING_MATRIX_SCALAR_MAT2 = prove
 (`!(k:K ring) c.
        ring_matrix_scalar k c:K^2^2 = ring_mat2 c (ring_0 k) (ring_0 k) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2;
           ARITH]);;

let GENERAL_LINEAR_GROUP_CHARACTER_SQUARE_SL2 = prove
 (`!(k:K ring) (H:K^2^2->bool) (chi:K^2^2->K) s g.
        ~(ring_char k = 0) /\ s subfield_of k /\
        H subgroup_of general_linear_group k /\
        g IN group_carrier(general_linear_group k) /\
        (!a b c d. a IN s /\ b IN s /\ c IN s /\ d IN s /\
                   ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k
                   ==> ring_matrix_mul k g
                        (ring_matrix_mul k (ring_mat2 a b c d)
                          (ring_matrix_inv k g)) IN H) /\
        (!h. h IN H
             ==> ?z a b c d.
                    z IN ring_carrier k /\
                    a IN s /\ b IN s /\ c IN s /\ d IN s /\
                    ~(ring_sub k (ring_mul k a d) (ring_mul k b c) =
                      ring_0 k) /\
                    ring_matrix_mul k (ring_matrix_inv k g)
                      (ring_matrix_mul k h g) =
                    ring_mat2 (ring_mul k z a) (ring_mul k z b)
                              (ring_mul k z c) (ring_mul k z d)) /\
        group_homomorphism
          (subgroup_generated (general_linear_group k) H,unit_group k) chi /\
        (!h. h IN H ==> ring_pow k (chi h) (ring_char k - 1) = ring_1 k) /\
        (!c. ring_matrix_scalar k c IN H
             ==> chi(ring_matrix_scalar k c) = ring_1 k)
        ==> !h. h IN H ==> ring_pow k (chi h) 2 = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `H:K^2^2->bool`; `chi:K^2^2->K`; `s:K->bool`;
                 `g:K^2^2`] GENERAL_LINEAR_GROUP_CHARACTER_SL2_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `h:K^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:K^2^2` o
    check (is_exists o rand o snd o strip_forall o concl)) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`z:K`; `a:K`; `b:K`; `c:K`; `d:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:K. x IN s ==> x IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN
   `(a:K) IN ring_carrier k /\ b IN ring_carrier k /\
    c IN ring_carrier k /\ d IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `s:K->bool`;
                 `ring_sub k (ring_mul k a d) (ring_mul k b c):K`]
    IN_SUBFIELD_LINV) THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL] THEN
  ABBREV_TAC
   `e = ring_inv k (ring_sub k (ring_mul k a d) (ring_mul k b c)):K` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(e:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `S = ring_mat2
         (ring_mul k e (ring_add k (ring_mul k a a) (ring_mul k b c)))
         (ring_mul k e (ring_add k (ring_mul k a b) (ring_mul k b d)))
         (ring_mul k e (ring_add k (ring_mul k c a) (ring_mul k d c)))
         (ring_mul k e (ring_add k (ring_mul k c b)
                        (ring_mul k d d))):K^2^2` THEN
  ABBREV_TAC `lam = ring_mul k (ring_mul k z z)
                      (ring_sub k (ring_mul k a d) (ring_mul k b c)):K` THEN
  SUBGOAL_THEN
   `ring_sub k
     (ring_mul k
       (ring_mul k e (ring_add k (ring_mul k a a) (ring_mul k b c)))
       (ring_mul k e (ring_add k (ring_mul k c b) (ring_mul k d d))))
     (ring_mul k
       (ring_mul k e (ring_add k (ring_mul k a b) (ring_mul k b d)))
       (ring_mul k e (ring_add k (ring_mul k c a) (ring_mul k d c)))) =
    ring_1(k:K ring)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul k
       (ring_mul k (ring_sub k (ring_mul k a d) (ring_mul k b c)) e)
       (ring_mul k (ring_sub k (ring_mul k a d) (ring_mul k b c)) e):K` THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(e:K) IN ring_carrier k`; `(d:K) IN ring_carrier k`;
        `(c:K) IN ring_carrier k`; `(b:K) IN ring_carrier k`;
        `(a:K) IN ring_carrier k`] THEN
      CONV_TAC RING_RULE;
      ASM_SIMP_TAC[RING_MUL_LID; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k g (ring_matrix_mul k S (ring_matrix_inv k g)) IN H /\
    (chi:K^2^2->K)
     (ring_matrix_mul k g (ring_matrix_mul k S (ring_matrix_inv k g))) =
    ring_1 k`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `S:K^2^2` o rhs o concl)) THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_mul k z a) (ring_mul k z b)
              (ring_mul k z c) (ring_mul k z d) IN
    group_carrier(general_linear_group(k:K ring)) /\
    (h:K^2^2) IN group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; DISCH_TAC] THEN
    UNDISCH_TAC
     `ring_matrix_mul k (ring_matrix_inv k g) (ring_matrix_mul k h g) =
      ring_mat2 (ring_mul k z a) (ring_mul k z b) (ring_mul k z c)
                (ring_mul k z d):K^2^2` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    ASM_SMT_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (lam:K)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (ring_mul k z a) (ring_mul k z b)
                (ring_mul k z c) (ring_mul k z d) IN
      group_carrier(general_linear_group(k:K ring))` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "lam" THEN
    MAP_EVERY UNDISCH_TAC
     [`(z:K) IN ring_carrier k`; `(d:K) IN ring_carrier k`;
      `(c:K) IN ring_carrier k`; `(b:K) IN ring_carrier k`;
      `(a:K) IN ring_carrier k`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar k lam IN
    group_carrier(general_linear_group(k:K ring):(K^2^2)group) /\
    (S:K^2^2) IN group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `S:K^2^2` o rhs o concl)) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_UNIT_1; RING_MUL;
                 RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h1 h2. h1 IN H /\ h2 IN H
             ==> (chi:K^2^2->K)(ring_matrix_mul k h1 h2) =
                 ring_mul k (chi h1) (chi h2)) /\
    (!h. h IN H ==> chi h IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
      (subgroup_generated (general_linear_group k) H,unit_group k)
      (chi:K^2^2->K)` THEN
    ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP;
                 UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k ((chi:K^2^2->K) h) 2 = chi(ring_matrix_mul k h h)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k h h =
    ring_matrix_mul k (ring_matrix_scalar k lam)
      (ring_matrix_mul k g (ring_matrix_mul k S (ring_matrix_inv k g))):K^2^2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `h = ring_matrix_mul k g
           (ring_matrix_mul k
             (ring_mat2 (ring_mul k z a) (ring_mul k z b)
                        (ring_mul k z c) (ring_mul k z d))
             (ring_matrix_inv k g)):K^2^2`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_matrix_mul k (ring_matrix_inv k g) (ring_matrix_mul k h g) =
        ring_mat2 (ring_mul k z a) (ring_mul k z b) (ring_mul k z c)
                  (ring_mul k z d):K^2^2` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                  GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
                                           GENERAL_LINEAR_GROUP)))] THEN
      GROUP_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul k g
       (ring_matrix_mul k
         (ring_matrix_mul k
           (ring_mat2 (ring_mul k z a) (ring_mul k z b)
                      (ring_mul k z c) (ring_mul k z d))
           (ring_mat2 (ring_mul k z a) (ring_mul k z b)
                      (ring_mul k z c) (ring_mul k z d)))
         (ring_matrix_inv k g)):K^2^2` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                  GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
                                           GENERAL_LINEAR_GROUP)))] THEN
      GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k
        (ring_mat2 (ring_mul k z a) (ring_mul k z b)
                   (ring_mul k z c) (ring_mul k z d))
        (ring_mat2 (ring_mul k z a) (ring_mul k z b)
                   (ring_mul k z c) (ring_mul k z d)) =
      ring_matrix_mul k (ring_matrix_scalar k lam) (S:K^2^2)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `!x:K. x IN ring_carrier k
              ==> ring_mul k lam (ring_mul k e x) =
                  ring_mul k (ring_mul k z z) x`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN EXPAND_TAC "lam" THEN
        TRANS_TAC EQ_TRANS
         `ring_mul k (ring_mul k z z)
            (ring_mul k (ring_mul k (ring_sub k (ring_mul k a d)
                                       (ring_mul k b c)) e) x):K` THEN
        CONJ_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`(x:K) IN ring_carrier k`; `(z:K) IN ring_carrier k`;
            `(e:K) IN ring_carrier k`; `(d:K) IN ring_carrier k`;
            `(c:K) IN ring_carrier k`; `(b:K) IN ring_carrier k`;
            `(a:K) IN ring_carrier k`] THEN
          CONV_TAC RING_RULE;
          ASM_SIMP_TAC[RING_MUL_LID]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `S:K^2^2` o rhs o concl)) THEN
      REWRITE_TAC[RING_MATRIX_SCALAR_MAT2] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_ADD; RING_0;
                   RING_MAT2_EQ] THEN
      W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
        (ISPECL [`k:K ring`; `lam:K`; `ring_0 k:K`; `ring_0 k:K`; `lam:K`]
                RING_MATRIX_MUL_MAT2) (rand w))) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_0]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL;
                   RING_ADD] THEN
      REPEAT CONJ_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(z:K) IN ring_carrier k`; `(e:K) IN ring_carrier k`;
        `(d:K) IN ring_carrier k`; `(c:K) IN ring_carrier k`;
        `(b:K) IN ring_carrier k`; `(a:K) IN ring_carrier k`] THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `lam:K`; `g:K^2^2`]
      RING_MATRIX_SCALAR_CENTRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `g IN group_carrier(general_linear_group(k:K ring):(K^2^2)group)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_scalar k lam IN (H:K^2^2->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(!x y. x IN H /\ y IN H ==> ring_matrix_mul k x y IN H) /\
      (!x. x IN H ==> ring_matrix_inv k x IN (H:K^2^2->bool))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                  GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
                                           GENERAL_LINEAR_GROUP)))] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check
       ((=) `ring_matrix_mul k h h:K^2^2` o lhs o concl)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_scalar k lam =
      ring_matrix_mul k (ring_matrix_mul k h h)
       (ring_matrix_inv k
         (ring_matrix_mul k g
           (ring_matrix_mul k S (ring_matrix_inv k g)))):K^2^2`
    SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                  GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
                                           GENERAL_LINEAR_GROUP)))] THEN
      GROUP_TAC;
      POP_ASSUM(K ALL_TAC) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Group cohomology (generic lemmas for B3 and B4). If |G| is a unit of the  *)
(* ring, H^n(G,M) = 0 for n >= 1 (TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD, the    *)
(* abstract form of contcohomology.ml's                                      *)
(* GROUP_CONTINUOUS_COHOMOLOGY_FINITE_UNIT). If H^1(h,M) = 0 for a subgroup  *)
(* h of unit index, then H^1(G,M) = 0, as corestriction after restriction is *)
(* multiplication by the index                                               *)
(* (TRIVIAL_GROUP_COHOMOLOGY_1_RESTRICTION_UNIT_INDEX). For G cyclic and M   *)
(* finite, H^1 = 0 as soon as the invariants are norms: the Tate group in    *)
(* degree 0 is then trivial, so by the Herbrand quotient the one in degree   *)
(* -1 is, and it is isomorphic to H^1                                        *)
(* (TRIVIAL_GROUP_COHOMOLOGY_1_CYCLIC_NORMS); the inclusion transfers along  *)
(* an isomorphism of G-modules (GROUP_INVARIANTS_SUBSET_NORMS_ISOMORPHISM).  *)
(* A character into the units makes the ring a G-module                      *)
(* (GROUP_MODULE_RING_CHARACTER), and hom_module_action does not see a       *)
(* passage to a subgroup (HOM_MODULE_ACTION_SUBGROUP_GENERATED). A crossed   *)
(* homomorphism that vanishes on the kernel of an onto homomorphism q,       *)
(* through which the action factors, descends along q                        *)
(* (CROSSED_HOMOMORPHISMS_DESCENT), and principal crossed homomorphisms pull *)
(* back (PRINCIPAL_CROSSED_HOMOMORPHISMS_PULLBACK). If x acts on M as the    *)
(* scalar l and c vanishes on the commutators g x g^-1 x^-1, which act       *)
(* trivially, then g(c(x)) = c(x) + (l - 1) c(g)                             *)
(* (CROSSED_HOMOMORPHISM_COMMUTATOR_SCALAR); so over a field c is principal  *)
(* if l <> 1 (CROSSED_HOMOMORPHISM_COMMUTATOR_SCALAR_PRINCIPAL), and c(x) is *)
(* invariant if x acts trivially                                             *)
(* (CROSSED_HOMOMORPHISM_COMMUTATOR_INVARIANT). A homomorphism kills g x     *)
(* g^-1 x^-1 when the images of g and x commute                              *)
(* (GROUP_HOMOMORPHISM_COMMUTATOR_COMMUTING). An element acting on M by a    *)
(* scalar acts trivially on Hom(M,M) (HOM_MODULE_ACTION_SMUL_ACTION), and    *)
(* one acting trivially on M acts on the chi-twisted dual as chi(g)          *)
(* (HOM_MODULE_ACTION_TRIVIAL_CHARACTER).                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_COMMUTATOR_COMMUTING = prove
 (`!G H (f:A->B) g x.
        group_homomorphism(G,H) f /\
        g IN group_carrier G /\ x IN group_carrier G /\
        group_mul H (f g) (f x) = group_mul H (f x) (f g)
        ==> f(group_mul G g (group_mul G x
                (group_mul G (group_inv G g) (group_inv G x)))) =
            group_id H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->B) g IN group_carrier H /\ f x IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                      MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
  TRANS_TAC EQ_TRANS
   `group_mul H (group_mul H ((f:A->B) g) (f x))
      (group_mul H (group_inv H (f g)) (group_inv H (f x)))` THEN
  CONJ_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[] THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Matrix actions in rank 2. matrix_action a r g is a module homomorphism    *)
(* whenever r g is a matrix (MODULE_HOMOMORPHISM_MATRIX_ACTION), its values  *)
(* are in the free module (MATRIX_ACTION_IN_FREE_MODULE), and for r g =      *)
(* ring_mat2 a b c d it has the two coordinates a v0 + b v1 and c v0 + d v1  *)
(* (MATRIX_ACTION_MAT2); a scalar matrix c acts as multiplication by c       *)
(* (MATRIX_ACTION_SCALAR). For homomorphisms r into GL_2(k) and chi into the *)
(* units, with 2 a unit, (Ms, acts) is a G-module                            *)
(* (GROUP_MODULE_DUAL_TRACE_ZERO_TWIST). If r x is a scalar matrix, acts x   *)
(* is multiplication by chi(x) (DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR), and    *)
(* every commutator g x g^-1 x^-1 has r = 1 and acts trivially on Ms         *)
(* (DUAL_TRACE_ZERO_TWIST_COMMUTATOR_SCALAR).                                *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_MAT2 = prove
 (`!(k:K ring) (r:H->K^2^2) g a b c d v.
        r g = ring_mat2 a b c d /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> matrix_action k r g v 0 =
            ring_add k (ring_mul k a (v 0)) (ring_mul k b (v 1)) /\
            matrix_action k r g v 1 =
            ring_add k (ring_mul k c (v 0)) (ring_mul k d (v 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:num->K) 0 IN ring_carrier k /\ v 1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < 2}` THEN ASM_REWRITE_TAC[IN_ELIM_THM; ARITH];
    ALL_TAC] THEN
  SIMP_TAC[MATRIX_ACTION_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_MAT2_COMPONENT; ARITH]);;

let GROUP_MODULE_DUAL_TRACE_ZERO_TWIST = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K).
        field k /\ ~(ring_char k divides 2) /\
        group_homomorphism(G,general_linear_group k) r /\
        group_homomorphism(G,unit_group k) chi
        ==> group_module k G
              (dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2})))
              (hom_module_action G
                 (trace_zero_module k (free_module k {i:num | i < 2}))
                 (hom_module_action G (free_module k {i:num | i < 2})
                    (matrix_action k r) (matrix_action k r))
                 (\g. ring_mul k (chi g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module k (G:H group) (free_module k {i:num | i < 2})
      (matrix_action k (r:H->K^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G (trace_zero_module k (free_module k {i:num | i < 2}))
      (hom_module_action G (free_module k {i | i < 2})
         (matrix_action k r) (matrix_action k (r:H->K^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                 FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K).
       dual_module k M = hom_module k (M,(ring_additive_group k,ring_mul k))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FORALL_PAIR_THM; dual_module]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN
  ASM_SIMP_TAC[GROUP_MODULE_RING_CHARACTER]);;

let DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K) g z m.
        field k /\ ~(ring_char k divides 2) /\
        group_homomorphism(G,general_linear_group k) r /\
        g IN group_carrier G /\ r g = ring_matrix_scalar k z /\
        m IN group_carrier(FST(dual_module k
               (trace_zero_module k (free_module k {i:num | i < 2}))))
        ==> hom_module_action G
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i:num | i < 2})
                 (matrix_action k r) (matrix_action k r))
              (\g. ring_mul k (chi g)) g m =
            SND(dual_module k
                  (trace_zero_module k (free_module k {i:num | i < 2})))
              (chi g) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:K) IN ring_carrier k` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix k ((r:H->K^2^2) g)` MP_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[RING_MATRIX_SCALAR_MAT2; RING_MATRIX_MAT2] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (G:H group) (free_module k {i:num | i < 2})
      (matrix_action k (r:H->K^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G (trace_zero_module k (free_module k {i:num | i < 2}))
      (hom_module_action G (free_module k {i | i < 2})
         (matrix_action k r) (matrix_action k (r:H->K^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                 FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC HOM_MODULE_ACTION_TRIVIAL_CHARACTER THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `A:(num->K)->num->K` THEN DISCH_TAC THEN
  MATCH_MP_TAC HOM_MODULE_ACTION_SMUL_ACTION THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `z:K`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `g:H`; `z:K`; `v:num->K`]
      MATRIX_ACTION_SCALAR) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    UNDISCH_TAC
     `(A:(num->K)->num->K) IN group_carrier(FST(trace_zero_module k
        (free_module (k:K ring) {i:num | i < 2})))` THEN
    REWRITE_TAC[trace_zero_module; FST] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:X->bool) SUBSET t ==> (x:X) IN s ==> x IN t`) THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]]);;

let DUAL_TRACE_ZERO_TWIST_COMMUTATOR_SCALAR = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K) x z g.
        field k /\ ~(ring_char k divides 2) /\
        group_homomorphism(G,general_linear_group k) r /\
        group_homomorphism(G,unit_group k) chi /\
        x IN group_carrier G /\ r x = ring_matrix_scalar k z /\
        g IN group_carrier G
        ==> r(group_mul G g (group_mul G x
                (group_mul G (group_inv G g) (group_inv G x)))) =
            ring_matrix_1 k /\
            !m. m IN group_carrier(FST(dual_module k
                       (trace_zero_module k (free_module k {i:num | i < 2}))))
                ==> hom_module_action G
                      (trace_zero_module k (free_module k {i:num | i < 2}))
                      (hom_module_action G (free_module k {i:num | i < 2})
                         (matrix_action k r) (matrix_action k r))
                      (\g. ring_mul k (chi g))
                      (group_mul G g (group_mul G x
                         (group_mul G (group_inv G g) (group_inv G x))))
                      m = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:K) IN ring_carrier k` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix k ((r:H->K^2^2) x)` MP_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[RING_MATRIX_SCALAR_MAT2; RING_MATRIX_MAT2] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMMUTATOR_COMMUTING THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  X_GEN_TAC `m:((num->K)->num->K)->K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`;
                 `group_mul G g (group_mul G x
                    (group_mul G (group_inv G g) (group_inv G x))):H`;
                 `ring_1 k:K`; `m:((num->K)->num->K)->K`]
    DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR) THEN
  DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; RING_MATRIX_SCALAR_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(chi:H->K) (group_mul G g (group_mul G x
      (group_mul G (group_inv G g) (group_inv G x)))) = ring_1 k`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 UNIT_GROUP))] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMMUTATOR_COMMUTING THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:K ring` ABELIAN_UNIT_GROUP) THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`]
    GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 3 (B3b).                                                   *)
(* In characteristic 3, x^3 = 1 forces x = 1 (RING_CUBE_EQ_1_CHAR_3), and a  *)
(* matrix u <> 1 with u^3 = 1 is mat2 (1 + p) q z (1 - p) with p^2 + q z = 0 *)
(* (RING_MATRIX_CUBE_EQ_1_CHAR_3, via the Cayley-Hamilton form of u^3). For  *)
(* G = <s> of order 3 acting on k^2 through r with r s <> 1, the invariants  *)
(* of ad^0 are the trace-zero commutant of r s, a line by                    *)
(* TRACE_ZERO_COMMUTANT_2, and they are norms, since the norm of an explicit *)
(* matrix unit is a nonzero invariant: one coordinate is 4 z^2 or 4 q^2      *)
(* (TRACE_ZERO_INVARIANTS_NORMS_CHAR_3). With B1, chi = 1 on G and the       *)
(* Herbrand step, H^1(G,Ms) = 0 (H1_CYCLIC_3_DUAL_TRACE_ZERO). For finite H  *)
(* <= GL_2(k) with 9 not dividing |H|: if 3 does not divide |H|, H^1 = 0 as  *)
(* |H| is a unit; otherwise Cauchy gives u of order 3, restriction to <u> is *)
(* injective as the index is prime to 3, and H^1(<u>,Ms) = 0                 *)
(* (H1_GL2_DUAL_TRACE_ZERO_CHAR_3).                                          *)
(* ------------------------------------------------------------------------- *)

let RING_CUBE_EQ_1_CHAR_3 = prove
 (`!(k:K ring) x.
        field k /\ ring_char k = 3 /\ x IN ring_carrier k /\
        ring_mul k x (ring_mul k x x) = ring_1 k
        ==> x = ring_1 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num k 3 = ring_0(k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k x (ring_sub k x (ring_1 k)) IN ring_carrier(k:K ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_sub k x (ring_1 k)) 3 = ring_0(k:K ring)`
  MP_TAC THENL
   [MP_TAC(RING_RULE
     `(x:K) IN ring_carrier k
      ==> ring_pow k (ring_sub k x (ring_1 k)) 3 =
          ring_sub k
           (ring_sub k (ring_mul k x (ring_mul k x x)) (ring_1 k))
           (ring_mul k (ring_of_num k 3)
                       (ring_mul k x (ring_sub k x (ring_1 k))))`) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO; RING_SUB_RZERO; RING_1;
                 RING_0];
    ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_SUB; RING_1; ARITH; RING_SUB_EQ_0]]);;

let RING_MATRIX_CUBE_EQ_1_CHAR_3 = prove
 (`!(k:K ring) (u:K^2^2).
        field k /\ ring_char k = 3 /\ ring_matrix k u /\
        ring_matrix_mul k u (ring_matrix_mul k u u) = ring_matrix_1 k /\
        ~(u = ring_matrix_1 k)
        ==> ?p q r. p IN ring_carrier k /\ q IN ring_carrier k /\
                    r IN ring_carrier k /\
                    u = ring_mat2 (ring_add k (ring_1 k) p) q r
                                  (ring_sub k (ring_1 k) p) /\
                    ring_add k (ring_mul k p p) (ring_mul k q r) = ring_0 k /\
                    ~(p = ring_0 k /\ q = ring_0 k /\ r = ring_0 k)`,
  let x11 = `ring_add k
        (ring_mul k a (ring_add k (ring_mul k a a) (ring_mul k b c)))
        (ring_mul k b (ring_add k (ring_mul k c a) (ring_mul k d c))):K`
  and x12 = `ring_add k
        (ring_mul k a (ring_add k (ring_mul k a b) (ring_mul k b d)))
        (ring_mul k b (ring_add k (ring_mul k c b) (ring_mul k d d))):K`
  and x21 = `ring_add k
        (ring_mul k c (ring_add k (ring_mul k a a) (ring_mul k b c)))
        (ring_mul k d (ring_add k (ring_mul k c a) (ring_mul k d c))):K`
  and x22 = `ring_add k
        (ring_mul k c (ring_add k (ring_mul k a b) (ring_mul k b d)))
        (ring_mul k d (ring_add k (ring_mul k c b) (ring_mul k d d))):K` in
  let step x =
    TRANS_TAC EQ_TRANS x THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(d:K) IN ring_carrier k`; `(c:K) IN ring_carrier k`;
        `(b:K) IN ring_carrier k`; `(a:K) IN ring_carrier k`] THEN
      CONV_TAC RING_RULE;
      FIRST_ASSUM ACCEPT_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num k 3 = ring_0(k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`a = (u:K^2^2)$1$1`; `b = (u:K^2^2)$1$2`;
    `c = (u:K^2^2)$2$1`; `d = (u:K^2^2)$2$2`] THEN
  SUBGOAL_THEN `u = ring_mat2 a b c (d:K)` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "d"] THEN
    MATCH_ACCEPT_TAC RING_MAT2_EXPAND;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MATRIX_MAT2; RING_MATRIX_1_MAT2;
                              RING_MAT2_COMPONENT; RING_MAT2_EQ]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_conj(concl th) && is_comb(lhand(concl th)) &&
    fst(dest_const(fst(strip_comb(lhand(concl th))))) = "IN")) THEN
  UNDISCH_TAC
   `ring_matrix_mul k (ring_mat2 a b c d)
      (ring_matrix_mul k (ring_mat2 a b c d) (ring_mat2 a b c d)) =
    ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1(k:K ring)):K^2^2` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
                           (ring_sub k (ring_mul k a d) (ring_mul k b c))) b =
    ring_0(k:K ring) /\
    ring_mul k (ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
                           (ring_sub k (ring_mul k a d) (ring_mul k b c))) c =
    ring_0 k /\
    ring_sub k
     (ring_mul k (ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
                             (ring_sub k (ring_mul k a d) (ring_mul k b c))) a)
     (ring_mul k (ring_add k a d)
                 (ring_sub k (ring_mul k a d) (ring_mul k b c))) =
    ring_1 k /\
    ring_sub k
     (ring_mul k (ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
                             (ring_sub k (ring_mul k a d) (ring_mul k b c))) d)
     (ring_mul k (ring_add k a d)
                 (ring_sub k (ring_mul k a d) (ring_mul k b c))) =
    ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [step x12; step x21; step x11; step x22];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
               (ring_sub k (ring_mul k a d) (ring_mul k b c)) =
    ring_0(k:K ring)` THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
                 (ring_sub k (ring_mul k a d) (ring_mul k b c)) IN
      ring_carrier(k:K ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN `b = ring_0(k:K ring) /\ c = ring_0 k` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_mul k (ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
          (ring_sub k (ring_mul k a d) (ring_mul k b c))) b =
        ring_0(k:K ring)` THEN
      UNDISCH_TAC
       `ring_mul k (ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
          (ring_sub k (ring_mul k a d) (ring_mul k b c))) c =
        ring_0(k:K ring)` THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:K. x IN ring_carrier k /\ ring_mul k x (ring_mul k x x) = ring_1 k
            ==> x = ring_1 k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul k x (ring_sub k x (ring_1 k)) IN ring_carrier(k:K ring)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow k (ring_sub k x (ring_1 k)) 3 = ring_0(k:K ring)`
      MP_TAC THENL
       [MP_TAC(RING_RULE
         `(x:K) IN ring_carrier k
          ==> ring_pow k (ring_sub k x (ring_1 k)) 3 =
              ring_sub k
               (ring_sub k (ring_mul k x (ring_mul k x x)) (ring_1 k))
               (ring_mul k (ring_of_num k 3)
                           (ring_mul k x (ring_sub k x (ring_1 k))))`) THEN
        ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO; RING_SUB_RZERO; RING_1;
                     RING_0];
        ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_SUB; RING_1; ARITH; RING_SUB_EQ_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:K) = ring_1 k /\ d = ring_1 k` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
       [UNDISCH_TAC (mk_eq(x11,`ring_1(k:K ring)`));
        UNDISCH_TAC (mk_eq(x22,`ring_1(k:K ring)`))] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_ADD_LZERO; RING_MUL; RING_ADD; RING_0];
      ASM_SMT_TAC[]]] THEN
  UNDISCH_TAC
   `ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
               (ring_sub k (ring_mul k a d) (ring_mul k b c)) =
    ring_0(k:K ring)` THEN
  UNDISCH_TAC
   `ring_sub k
     (ring_mul k (ring_sub k (ring_mul k (ring_add k a d) (ring_add k a d))
                             (ring_sub k (ring_mul k a d) (ring_mul k b c))) a)
     (ring_mul k (ring_add k a d)
                 (ring_sub k (ring_mul k a d) (ring_mul k b c))) =
    ring_1(k:K ring)` THEN
  ABBREV_TAC `t = ring_add k a (d:K)` THEN
  ABBREV_TAC `dl = ring_sub k (ring_mul k a d) (ring_mul k b (c:K))` THEN
  SUBGOAL_THEN `(t:K) IN ring_carrier k /\ dl IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "dl"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul k t t = (dl:K)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_sub k (ring_mul k t t) dl = ring_0(k:K ring)` THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k t (ring_mul k t t) = ring_neg k (ring_1(k:K ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub k (ring_mul k (ring_sub k (ring_mul k t t) dl) a)
                 (ring_mul k t dl) = ring_1(k:K ring)` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO; RING_SUB_LZERO; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_NEG_NEG; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k t (ring_1 k) = ring_0(k:K ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `ring_add k t (ring_1 k):K`; `3`]
      FIELD_POW_EQ_0) THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; ARITH] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(RING_RULE
     `(t:K) IN ring_carrier k
      ==> ring_pow k (ring_add k t (ring_1 k)) 3 =
          ring_add k (ring_add k (ring_mul k t (ring_mul k t t)) (ring_1 k))
           (ring_mul k (ring_of_num k 3)
                       (ring_mul k t (ring_add k t (ring_1 k))))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_mul k t (ring_add k t (ring_1 k)) IN ring_carrier(k:K ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LNEG; RING_ADD_RZERO; RING_1;
                 RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `dl = ring_1(k:K ring)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `dl:K` o rhs o concl)) THEN
    SUBGOAL_THEN `t = ring_neg k (ring_1(k:K ring))` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_add k t (ring_1 k) = ring_0(k:K ring)` THEN
      ASM_SIMP_TAC[RING_ADD_EQ_0; RING_1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_NEG_NEG];
      SIMP_TAC[RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_1; RING_NEG;
               RING_MUL_LID; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `d = ring_sub k (ring_1 k) (ring_sub k a (ring_1(k:K ring)))`
  ASSUME_TAC THENL
   [MP_TAC(RING_RULE
     `(a:K) IN ring_carrier k /\ (d:K) IN ring_carrier k
      ==> ring_sub k (ring_1 k) (ring_sub k a (ring_1 k)) =
          ring_sub k (ring_add k d (ring_of_num k 3))
                     (ring_add k (ring_add k a d) (ring_1 k))`) THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_sub k a (ring_1(k:K ring))`; `b:K`; `c:K`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(a:K) IN ring_carrier k` THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(RING_RULE
     `(a:K) IN ring_carrier k /\ (b:K) IN ring_carrier k /\
      (c:K) IN ring_carrier k /\ (d:K) IN ring_carrier k
      ==> ring_add k (ring_mul k (ring_sub k a (ring_1 k))
                                 (ring_sub k a (ring_1 k)))
                     (ring_mul k b c) =
          ring_add k
           (ring_sub k (ring_mul k a (ring_add k (ring_add k a d) (ring_1 k)))
                       (ring_mul k (ring_of_num k 3) a))
           (ring_sub k (ring_1 k)
                       (ring_sub k (ring_mul k a d) (ring_mul k b c)))`) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB_REFL; RING_ADD_RZERO;
                 RING_SUB_RZERO; RING_0; RING_1];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_conj(rand(concl th)))) THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_sub k a (ring_1 k) = ring_0(k:K ring)` THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_SUB_RZERO] THEN
    SIMP_TAC[RING_SUB_REFL; RING_SUB_RZERO; RING_1]]);;

let TRACE_ZERO_INVARIANTS_NORMS_CHAR_3 = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) s.
        field k /\ ring_char k = 3 /\
        group_homomorphism(G,general_linear_group k) r /\
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 3 /\
        s IN group_carrier G /\ subgroup_generated G {s} = G /\
        ~(r s = ring_matrix_1 k)
        ==> group_invariants G
          (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i | i < 2})
                 (matrix_action k r) (matrix_action k r)) SUBSET
            group_image (FST(trace_zero_module k (free_module k {i | i < 2})),
                         FST(trace_zero_module k (free_module k {i | i < 2})))
              (group_module_norm G
               (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2})
                    (matrix_action k r) (matrix_action k r)))`,
  let cf_check2 th =
      try let b = snd(dest_forall(concl th)) in
          is_imp b && length(conjuncts(rand b)) = 6 &&
          can (find_term (fun t ->
                 try fst(dest_const(fst(strip_comb t))) = "group_pow"
                 with Failure _ -> false)) b
      with Failure _ -> false
    and y0_check th = is_forall(concl th) &&
      can (find_term ((=) `Y0:(num->K)->num->K`)) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "group_module_norm"))
                             (concl th)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `s:H`] FINITE_CYCLIC_GROUP_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G s (group_pow G s 2) = group_id G /\
      group_pow G (s:H) 3 = group_id G`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`3`; `0`] o check (is_forall o concl)) THEN
        REWRITE_TAC[group_pow; CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[num_CONV `3`; group_pow]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_inv G s = group_pow G (s:H) 2 /\ group_inv G (group_pow G s 2) = s`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_LINV_UNIQUE; GROUP_RINV_UNIQUE; GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier G = {group_id G, s, group_pow G (s:H) 2}`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `group_carrier(G:H group)`)) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_INSERT;
                  NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:H` THEN
      REWRITE_TAC[ARITH_RULE `n < 3 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
      ASM_MESON_TAC[group_pow; GROUP_POW_1];
      ALL_TAC] THEN
  SUBGOAL_THEN
       `(!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> (r:H->K^2^2)(group_mul G x y) = ring_matrix_mul k
                 (r x) (r y)) /\
        r(group_id G) = ring_matrix_1 k /\
        (!x. x IN group_carrier G ==> ring_matrix k (r x))`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `group_homomorphism(G,general_linear_group k)
                     (r:H->K^2^2)` THEN
        REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP; SUBSET;
                    FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(r:H->K^2^2)(group_pow G s 2) = ring_matrix_mul k (r s) (r s) /\
        ring_matrix_mul k (r s) (ring_matrix_mul k (r s) (r s)) =
          ring_matrix_1 k`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[GROUP_POW_2]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        TRANS_TAC EQ_TRANS `(r:H->K^2^2)(group_mul G s (group_pow G s 2))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[GROUP_POW];
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) s`]
             RING_MATRIX_CUBE_EQ_1_CHAR_3) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:K` (X_CHOOSE_THEN `q:K`
        (X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
       `(r:H->K^2^2)(group_pow G s 2) =
        ring_mat2
         (ring_add k (ring_mul k (ring_add k (ring_1 k) p)
                      (ring_add k (ring_1 k) p))
                     (ring_mul k q z))
         (ring_add k (ring_mul k (ring_add k (ring_1 k) p) q)
                     (ring_mul k q (ring_sub k (ring_1 k) p)))
         (ring_add k (ring_mul k z (ring_add k (ring_1 k) p))
                     (ring_mul k (ring_sub k (ring_1 k) p) z))
         (ring_add k (ring_mul k z q)
                     (ring_mul k (ring_sub k (ring_1 k) p)
                      (ring_sub k (ring_1 k) p)))`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_SUB; RING_1];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_module k G (free_module k {i:num | i < 2}) (matrix_action k r) /\
        group_module k G (trace_zero_module k (free_module k {i:num | i < 2}))
          (hom_module_action G (free_module k {i | i < 2})
             (matrix_action k r) (matrix_action k (r:H->K^2^2)))`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`]
            GROUP_MODULE_MATRIX_ACTION) THEN
          ASM_REWRITE_TAC[DIMINDEX_2];
          DISCH_TAC THEN MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
          ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE;
                       MODULE_DIMENSION_FREE_MODULE;
                       FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
          CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
          CONV_TAC NUM_REDUCE_CONV];
        ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                     `IMAGE (free_module_basis (k:K ring) {i:num | i < 2})
                            {i:num | i < 2}`]
        TRACE_ZERO_MODULE) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
                   MODULE_BASIS_FREE_MODULE] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `!g. g IN group_carrier G
            ==> module_homomorphism k
                 (free_module k {i:num | i < 2},free_module k {i:num | i < 2})
                 (matrix_action k (r:H->K^2^2) g)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `g:H`]
          MODULE_HOMOMORPHISM_MATRIX_ACTION) THEN
        ASM_SIMP_TAC[DIMINDEX_2];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_of_num k 2 = ring_0(k:K ring))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_MOD] THEN CONV_TAC
        NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(ring_add k (ring_1 k) p) IN ring_carrier k /\
        (ring_sub k (ring_1 k) p) IN ring_carrier(k:K ring)`
      STRIP_ASSUME_TAC THENL
      [ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
       `~(?c. c IN ring_carrier k /\
              !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
                  ==> matrix_action k (r:H->K^2^2) s x =
                      SND(free_module k {i | i < 2}) c x)`
      ASSUME_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(fun th ->
          MP_TAC(SPEC `free_module_basis (k:K ring) {i:num | i < 2} 0` th) THEN
          MP_TAC(SPEC `free_module_basis (k:K ring) {i:num | i < 2} 1` th)) THEN
        ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; ARITH] THEN
        DISCH_THEN(fun th1 -> DISCH_THEN(fun th0 ->
          MP_TAC(CONJ (AP_THM th0 `0`) (CONJ (AP_THM th0 `1`)
                 (CONJ (AP_THM th1 `0`) (AP_THM th1 `1`)))))) THEN
        MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `s:H`;
                       `ring_add k (ring_1 k) p:K`; `q:K`; `z:K`;
                       `ring_sub k (ring_1 k) p:K`;
                       `free_module_basis (k:K ring) {i:num | i < 2} 0`]
          MATRIX_ACTION_MAT2) THEN
        MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `s:H`;
                       `ring_add k (ring_1 k) p:K`; `q:K`; `z:K`;
                       `ring_sub k (ring_1 k) p:K`;
                       `free_module_basis (k:K ring) {i:num | i < 2} 1`]
          MATRIX_ACTION_MAT2) THEN
        ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; ARITH] THEN
        DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
        DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
        ASM_SIMP_TAC[FREE_MODULE_2_COORDINATES; ARITH; RING_MUL_RID;
                     RING_MUL_RZERO;
                     RING_ADD_RZERO; RING_ADD_LZERO] THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
          is_conj(rand(concl th)))) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:K ring`; `ring_of_num k 2:K`; `p:K`]
               FIELD_MUL_EQ_0) THEN
        ASM_SIMP_TAC[RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        TRANS_TAC EQ_TRANS
         `ring_sub k (ring_add k (ring_1 k) p) (ring_sub k (ring_1 k) p):K` THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `(p:K) IN ring_carrier k` THEN CONV_TAC RING_RULE;
          ASM_SIMP_TAC[RING_SUB_REFL]];
        ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `matrix_action k (r:H->K^2^2) s`]
        TRACE_ZERO_COMMUTANT_2) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC
        NUM_REDUCE_CONV;
        DISCH_THEN(X_CHOOSE_THEN `f0:(num->K)->num->K` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
        aconv (concl th) `group_module k G (free_module k {i:num | i < 2})
                      (matrix_action k (r:H->K^2^2))`)) THEN
  SUBGOAL_THEN
       `!x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
            ==> matrix_action k r (group_pow G s 2)
                  (matrix_action k (r:H->K^2^2) s x) = x`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          aconv (concl th) `group_inv G s = group_pow G (s:H) 2`)) THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv G s:H`; `s:H`; `x:num->K`] o
          check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                           can (find_term ((=) `group_mul (G:H group)`))
                               (concl th))) THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
  SUBGOAL_THEN
       `!X. X IN group_invariants G
                   (trace_zero_module k (free_module k {i:num | i < 2}))
                   (hom_module_action G (free_module k {i | i < 2})
                      (matrix_action k r) (matrix_action k (r:H->K^2^2)))
            ==> X IN module_span k
                      (hom_module k (free_module k {i | i < 2},
                                     free_module k {i | i < 2})) {f0}`
      ASSUME_TAC THENL
       [X_GEN_TAC `X:(num->K)->num->K` THEN
            REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
              can (find_term (fun t -> is_const t && fst(dest_const t) =
                              "module_span"))
                  (concl th))) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        UNDISCH_TAC
             `(X:(num->K)->num->K) IN
              group_carrier(FST(trace_zero_module (k:K ring)
                                       (free_module k {i:num | i < 2})))` THEN
            ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
            FIRST_X_ASSUM(MP_TAC o SPEC `s:H` o check (fun th ->
              is_forall(concl th) &&
              can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                           "hom_module_action"
                                       with Failure _ -> false))
                                         (concl th))) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN(MP_TAC o C AP_THM
                       `matrix_action k (r:H->K^2^2) s x`) THEN
            REWRITE_TAC[hom_module_action; RESTRICTION] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
  SUBGOAL_THEN
       `!Y x i. Y IN group_carrier(FST(trace_zero_module k
                                        (free_module k {i:num | i < 2}))) /\
                x IN group_carrier(FST(free_module k {i:num | i < 2})) /\ i < 2
                ==> group_module_norm G
                      (trace_zero_module k (free_module k {i:num | i < 2}))
                      (hom_module_action G (free_module k {i | i < 2})
                         (matrix_action k r) (matrix_action k (r:H->K^2^2)))
                      Y x i =
                    ring_add k
                     (ring_add k (ring_add k (ring_0 k) (Y x i))
                       (matrix_action k r s
                          (Y (matrix_action k r (group_pow G s 2) x)) i))
                     (matrix_action k r (group_pow G s 2)
                        (Y (matrix_action k r s x)) i)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
            MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                           `trace_zero_module (k:K ring)
                            (free_module k {i:num | i < 2})`;
                           `hom_module_action G (free_module k {i | i < 2})
                             (matrix_action k r)
                               (matrix_action k (r:H->K^2^2))`;
                           `s:H`; `Y:(num->K)->num->K`]
                             GROUP_PARTIAL_NORM_ORDER) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                           `trace_zero_module (k:K ring)
                            (free_module k {i:num | i < 2})`;
                           `hom_module_action G (free_module k {i | i < 2})
                             (matrix_action k r)
                               (matrix_action k (r:H->K^2^2))`;
                           `s:H`; `Y:(num->K)->num->K`] GROUP_PARTIAL_NORM) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN(fun th ->
              let c = CONJUNCT1(CONJUNCT2(CONJUNCT2 th)) in
              MP_TAC(CONJ (CONJUNCT1(CONJUNCT2 th))
                      (CONJ (SPEC `2` c)
                       (CONJ (SPEC `1` c) (SPEC `0` c))))) THEN
            REWRITE_TAC[ARITH] THEN
            DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                         `free_module (k:K ring) {i:num | i < 2}`]
                           HOM_MODULE_GEN) THEN
          REWRITE_TAC[MODULE_FREE_MODULE] THEN
          DISCH_THEN(fun th ->
                     REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
          REWRITE_TAC[HOM_MODULE_ID] THEN
          SUBGOAL_THEN
           `!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
                ==> (Y:(num->K)->num->K) v IN
                    group_carrier(FST(free_module k {i:num | i < 2}))`
          ASSUME_TAC THENL
           [UNDISCH_TAC
             `(Y:(num->K)->num->K) IN
              group_carrier(FST(trace_zero_module (k:K ring)
                                       (free_module k {i:num | i < 2})))` THEN
            ASM_REWRITE_TAC[IN_ELIM_THM] THEN
            MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                           `free_module (k:K ring) {i:num | i < 2}`]
                             HOM_MODULE_GEN) THEN
            REWRITE_TAC[MODULE_FREE_MODULE] THEN
            DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
            REWRITE_TAC[IN_ELIM_THM] THEN
            SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
            ALL_TAC] THEN
          ASM_SIMP_TAC[RESTRICTION; hom_module_action; group_pow; GROUP_POW_1;
                       GROUP_INV_ID; GROUP_ID; GROUP_POW] THEN
          ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM];
        ALL_TAC] THEN
  SUBGOAL_THEN
       `(?Y0. Y0 IN group_carrier(FST(trace_zero_module k
                                        (free_module k {i:num | i < 2}))) /\
              ~(group_module_norm G
                  (trace_zero_module k (free_module k {i:num | i < 2}))
                  (hom_module_action G (free_module k {i | i < 2})
                     (matrix_action k r) (matrix_action k (r:H->K^2^2))) Y0 =
                group_id(FST(trace_zero_module k
                               (free_module k {i:num | i < 2})))))
        ==> group_invariants G
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i | i < 2})
                 (matrix_action k r) (matrix_action k r)) SUBSET
            group_image
              (FST(trace_zero_module k (free_module k {i | i < 2})),
               FST(trace_zero_module k (free_module k {i | i < 2})))
              (group_module_norm G
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2})
                    (matrix_action k r) (matrix_action k r)))`
      MATCH_MP_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `Y0:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                         `trace_zero_module (k:K ring)
                          (free_module k {i:num | i < 2})`;
                         `hom_module_action G (free_module k {i | i < 2})
                            (matrix_action k r) (matrix_action k (r:H->K^2^2))`]
            GROUP_MODULE_NORM) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`;
            `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                        free_module k {i:num | i < 2}))`;
            `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                        free_module k {i:num | i < 2}))`;
            `f0:(num->K)->num->K`] MODULE_SPAN_SING) THEN
        REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
           [ASM_SIMP_TAC[MODULE_HOM_MODULE; MODULE_FREE_MODULE]; DISCH_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC
           `group_module_norm G
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i | i < 2})
                 (matrix_action k r) (matrix_action k (r:H->K^2^2))) Y0` o
            check (fun th -> is_forall(concl th) &&
              can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "group_invariants"))
                                 (concl th) &&
              can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "module_span"))
                                 (concl th))) THEN
        ANTS_TAC THENL
           [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
                can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "group_invariants"))
                                   (concl th) &&
                not(can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "module_span"))
                                   (concl th)))) THEN
              UNDISCH_TAC
               `(Y0:(num->K)->num->K) IN
                group_carrier(FST(trace_zero_module (k:K ring)
                                           (free_module k {i:num | i
                                                           < 2})))` THEN
              ASM_REWRITE_TAC[];
            ALL_TAC] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check
                    (fun th -> is_eq(concl th) &&
            can (find_term (fun t -> is_const t && fst(dest_const t) =
                            "module_span"))
                (lhs(concl th)))) THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
          DISCH_THEN(X_CHOOSE_THEN `c0:K` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN
           `module k (hom_module k (free_module k {i:num | i < 2},
                                   free_module (k:K ring) {i:num | i < 2}))`
          ASSUME_TAC THENL
          [SIMP_TAC[MODULE_HOM_MODULE; MODULE_FREE_MODULE]; ALL_TAC] THEN
          SUBGOAL_THEN `~(c0 = ring_0(k:K ring))` ASSUME_TAC THENL
           [DISCH_TAC THEN
            UNDISCH_TAC
             `~(group_module_norm G
                  (trace_zero_module k (free_module k {i:num | i < 2}))
                  (hom_module_action G (free_module k {i | i < 2})
                     (matrix_action k r) (matrix_action k (r:H->K^2^2))) Y0 =
                group_id(FST(trace_zero_module k
                             (free_module k {i:num | i < 2}))))` THEN
            ASM_REWRITE_TAC[] THEN
            MP_TAC(REWRITE_RULE[PAIR] (ISPECL
             [`k:K ring`;
              `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                          free_module k {i:num | i < 2}))`;
              `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                          free_module k {i:num | i < 2}))`]
             MODULE_0_SMUL)) THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          REWRITE_TAC[SUBSET; group_image; IN_IMAGE] THEN
          X_GEN_TAC `X:(num->K)->num->K` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `X:(num->K)->num->K` o
            check (fun th -> is_forall(concl th) &&
              can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "group_invariants"))
                                 (concl th) &&
              can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "module_span"))
                                 (concl th))) THEN
          ASM_REWRITE_TAC[IN_ELIM_THM] THEN
          DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN
           `ring_inv k c0 IN ring_carrier k /\
            ring_mul k (ring_inv k c0) c0 = ring_1(k:K ring)`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[FIELD_UNIT; RING_INV; RING_MUL_LINV]; ALL_TAC] THEN
          SUBGOAL_THEN `ring_mul k c (ring_inv k c0) IN ring_carrier(k:K ring)`
          ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
          FIRST_ASSUM(MP_TAC o SPECL [`ring_mul k c (ring_inv k c0):K`;
                                      `Y0:(num->K)->num->K`] o CONJUNCT2 o
            GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
            check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                                 "module_homomorphism" &&
                                 can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "group_module_norm"))
                                   (concl th)
                             with Failure _ -> false)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
          MP_TAC(REWRITE_RULE[PAIR] (ISPECL
           [`k:K ring`;
            `FST(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
            `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`]
           MODULE_SMUL)) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o SPECL [`ring_mul k c (ring_inv k c0):K`;
                                     `Y0:(num->K)->num->K`]) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN
            UNDISCH_TAC
             `(Y0:(num->K)->num->K) IN
              group_carrier(FST(trace_zero_module (k:K ring)
                                         (free_module k {i:num | i < 2})))` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
          EXISTS_TAC
           `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                       free_module k {i:num | i < 2}))
              (ring_mul k c (ring_inv k c0)) Y0` THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
           `group_module_norm G
            (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i | i < 2})
               (matrix_action k r)
                 (matrix_action k (r:H->K^2^2)))
              (SND (trace_zero_module k (free_module k {i | i < 2}))
                 (ring_mul k c (ring_inv k c0)) Y0) =
            SND (trace_zero_module k (free_module k {i | i < 2}))
              (ring_mul k c (ring_inv k c0))
              (group_module_norm G
               (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2})
                  (matrix_action k r)
                    (matrix_action k r)) Y0)` THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MP_TAC(REWRITE_RULE[PAIR] (ISPECL
             [`k:K ring`;
              `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                          free_module k {i:num | i < 2}))`;
              `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                          free_module k {i:num | i < 2}))`]
             MODULE_MUL_SMUL)) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> W(fun (asl,w) ->
            MP_TAC(SPECL [`ring_mul k c (ring_inv k c0):K`; `c0:K`;
                          `f0:(num->K)->num->K`] th))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN
          ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID];
        SUBGOAL_THEN
           `!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
                ==> matrix_action k (r:H->K^2^2) s v IN
                    group_carrier(FST(free_module k {i:num | i < 2})) /\
                    matrix_action k r s v 0 =
                    ring_add k (ring_mul k (ring_add k (ring_1 k) p) (v 0))
                               (ring_mul k q (v 1)) /\
                    matrix_action k r s v 1 =
                    ring_add k (ring_mul k z (v 0))
                               (ring_mul k (ring_sub k (ring_1 k) p) (v 1)) /\
                    matrix_action k r (group_pow G s 2) v IN
                    group_carrier(FST(free_module k {i:num | i < 2})) /\
                    matrix_action k r (group_pow G s 2) v 0 =
                    ring_add k
                     (ring_mul k
                       (ring_add k (ring_mul k (ring_add k (ring_1 k) p)
                                               (ring_add k (ring_1 k) p))
                                   (ring_mul k q z)) (v 0))
                     (ring_mul k
                       (ring_add k (ring_mul k (ring_add k (ring_1 k) p) q)
                                   (ring_mul k q (ring_sub k (ring_1 k)
                                                  p))) (v 1)) /\
                    matrix_action k r (group_pow G s 2) v 1 =
                    ring_add k
                     (ring_mul k
                       (ring_add k (ring_mul k z (ring_add k (ring_1 k) p))
                                   (ring_mul k (ring_sub k (ring_1 k)
                                                p) z)) (v 0))
                     (ring_mul k
                       (ring_add k (ring_mul k z q)
                                   (ring_mul k (ring_sub k (ring_1 k) p)
                                               (ring_sub k (ring_1 k)
                                                p))) (v 1))`
          ASSUME_TAC THENL
           [REPEAT GEN_TAC THEN DISCH_TAC THEN
            REWRITE_TAC[REWRITE_RULE[DIMINDEX_2]
                        (ISPECL [`k:K ring`; `r:H->K^2^2`]
              MATRIX_ACTION_IN_FREE_MODULE)] THEN
            MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `s:H`;
                           `ring_add k (ring_1 k) p:K`; `q:K`; `z:K`;
                           `ring_sub k (ring_1 k) p:K`; `v:num->K`]
              MATRIX_ACTION_MAT2) THEN
            MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `group_pow G (s:H) 2`;
              `ring_add k (ring_mul k (ring_add k (ring_1 k) p)
                                      (ring_add k (ring_1 k) p))
                          (ring_mul k q z):K`;
              `ring_add k (ring_mul k (ring_add k (ring_1 k) p) q)
                          (ring_mul k q (ring_sub k (ring_1 k) p)):K`;
              `ring_add k (ring_mul k z (ring_add k (ring_1 k) p))
                          (ring_mul k (ring_sub k (ring_1 k) p) z):K`;
              `ring_add k (ring_mul k z q)
                          (ring_mul k (ring_sub k (ring_1 k) p)
                                      (ring_sub k (ring_1 k) p)):K`;
              `v:num->K`]
              MATRIX_ACTION_MAT2) THEN
            ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
            ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_MUL];
            ALL_TAC] THEN
        SUBGOAL_THEN
           `!a b c d. a IN ring_carrier k /\ b IN ring_carrier k /\
                      c IN ring_carrier k /\ d IN ring_carrier k /\
                      ring_add k a d = ring_0 k
                      ==> RESTRICTION (group_carrier(FST(free_module k
                                                         {i:num | i < 2})))
                            (matrix_action k (\g:H. ring_mat2 a b c d) s) IN
                          group_carrier(FST(trace_zero_module k
                                             (free_module k {i:num |
                                                             i < 2}))) /\
                          !v. v IN group_carrier(FST(free_module k
                                                     {i:num | i < 2}))
                              ==> RESTRICTION
                                    (group_carrier(FST(free_module k
                                                       {i:num | i < 2})))
                                    (matrix_action k
                                     (\g:H. ring_mat2 a b c d) s) v IN
                                  group_carrier(FST(free_module k
                                                    {i:num | i < 2})) /\
                                  RESTRICTION
                                    (group_carrier(FST(free_module k
                                                       {i:num | i < 2})))
                                    (matrix_action k
                                     (\g:H. ring_mat2 a b c d) s) v 0 =
                                  ring_add k (ring_mul k a (v 0))
                                    (ring_mul k b (v 1)) /\
                                  RESTRICTION
                                    (group_carrier(FST(free_module k
                                                       {i:num | i < 2})))
                                    (matrix_action k
                                     (\g:H. ring_mat2 a b c d) s) v 1 =
                                  ring_add k (ring_mul k c (v 0))
                                    (ring_mul k (d:K) (v 1))`
          ASSUME_TAC THENL
           [REPEAT GEN_TAC THEN STRIP_TAC THEN
            SUBGOAL_THEN
             `!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
                  ==> RESTRICTION
                        (group_carrier(FST(free_module k {i:num | i < 2})))
                        (matrix_action k (\g:H. ring_mat2 a b c d) s) v IN
                      group_carrier(FST(free_module k {i:num | i < 2})) /\
                      RESTRICTION
                        (group_carrier(FST(free_module k {i:num | i < 2})))
                        (matrix_action k (\g:H. ring_mat2 a b c d) s) v 0 =
                      ring_add k (ring_mul k a (v 0)) (ring_mul k b (v 1)) /\
                      RESTRICTION
                        (group_carrier(FST(free_module k {i:num | i < 2})))
                        (matrix_action k (\g:H. ring_mat2 a b c d) s) v 1 =
                      ring_add k (ring_mul k c (v 0)) (ring_mul k (d:K) (v 1))`
            ASSUME_TAC THENL
             [REPEAT GEN_TAC THEN DISCH_TAC THEN
              ASM_REWRITE_TAC[RESTRICTION] THEN
              REWRITE_TAC[REWRITE_RULE[DIMINDEX_2] (ISPECL
                [`k:K ring`; `(\g:H. ring_mat2 a b c d):H->K^2^2`]
                MATRIX_ACTION_IN_FREE_MODULE)] THEN
              MATCH_MP_TAC MATRIX_ACTION_MAT2 THEN ASM_REWRITE_TAC[];
              ASM_REWRITE_TAC[]] THEN
            MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                           `free_module (k:K ring) {i:num | i < 2}`]
                             HOM_MODULE_GEN) THEN
            REWRITE_TAC[MODULE_FREE_MODULE] THEN
            DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
            REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
            SUBGOAL_THEN
             `module_homomorphism k
                (free_module k {i:num | i < 2},free_module k {i:num | i < 2})
                (RESTRICTION (group_carrier(FST(free_module k {i:num | i < 2})))
                   (matrix_action k (\g:H. ring_mat2 a b c (d:K)) s))`
            ASSUME_TAC THENL
             [SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN;
                       MODULE_FREE_MODULE] THEN
              MP_TAC(ISPECL [`k:K ring`;
                             `(\g:H. ring_mat2 a b c d):H->K^2^2`; `s:H`]
                MODULE_HOMOMORPHISM_MATRIX_ACTION) THEN
              ASM_REWRITE_TAC[DIMINDEX_2; RING_MATRIX_MAT2];
              ASM_REWRITE_TAC[]] THEN
            MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`;
              `RESTRICTION (group_carrier(FST(free_module k {i:num | i < 2})))
                 (matrix_action k (\g:H. ring_mat2 a b c (d:K)) s)`]
                   FREE_MODULE_TRACE) THEN
            ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL] THEN DISCH_THEN
              SUBST1_TAC THEN
            W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o
              lhand o snd) THEN
            ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; ARITH;
                         FREE_MODULE_2_COORDINATES; RING_MUL_RID;
                         RING_MUL_RZERO;
                         RING_ADD_RZERO; RING_ADD_LZERO; RING_ADD];
            ALL_TAC] THEN
        ASM_CASES_TAC `z = ring_0(k:K ring)` THENL
           [FIRST_X_ASSUM SUBST_ALL_TAC THEN
              SUBGOAL_THEN `p = ring_0(k:K ring)` SUBST_ALL_TAC THENL
               [UNDISCH_TAC `ring_add k (ring_mul k p p)
                             (ring_mul k q (ring_0 k)) =
                             ring_0(k:K ring)` THEN
                ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL;
                             FIELD_MUL_EQ_0];
                ALL_TAC] THEN
              SUBGOAL_THEN `~(q = ring_0(k:K ring))` ASSUME_TAC THENL
               [ASM_SMT_TAC[]; ALL_TAC] THEN
              FIRST_X_ASSUM(MP_TAC o SPECL
                            [`ring_0 k:K`; `ring_0 k:K`; `ring_1 k:K`;
                                            `ring_0 k:K`] o
                check (fun th -> is_forall(concl th) &&
                  can (find_term (fun t -> is_const t && fst(dest_const t) =
                                  "ring_mat2"))
                      (concl th) &&
                  can (find_term (fun t -> is_const t &&
                                    fst(dest_const t) = "RESTRICTION"))
                                      (concl th))) THEN
              REWRITE_TAC[RING_0; RING_1] THEN ANTS_TAC THENL
               [SIMP_TAC[RING_ADD_LZERO; RING_0]; STRIP_TAC] THEN
              EXISTS_TAC
               `RESTRICTION (group_carrier(FST(free_module k {i:num | i < 2})))
                  (matrix_action k
                    (\g:H. ring_mat2 (ring_0 k) (ring_0 k) (ring_1 k)
                     (ring_0(k:K ring)))
                    s)` THEN
              ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
              FIRST_X_ASSUM(MP_TAC o C AP_THM `0` o
                C AP_THM `free_module_basis (k:K ring) {i:num | i < 2} 1` o
                check (fun th -> is_eq(concl th) &&
                  can (find_term (fun t -> is_const t &&
                                    fst(dest_const t) = "group_module_norm"))
                                      (concl th))) THEN
              ABBREV_TAC
               `Y0 = RESTRICTION
                (group_carrier(FST(free_module k {i:num | i < 2})))
                      (matrix_action k
                        (\g:H. ring_mat2 (ring_0 k) (ring_0 k) (ring_1 k)
                         (ring_0(k:K ring)))
                        s)` THEN
              ABBREV_TAC `e0 = free_module_basis (k:K ring)
                          {i:num | i < 2} 1` THEN
              SUBGOAL_THEN
               `e0 IN group_carrier(FST(free_module k {i:num | i < 2})) /\
                e0 0 = ring_0(k:K ring) /\ e0 1 = ring_1 k`
              STRIP_ASSUME_TAC THENL
               [EXPAND_TAC "e0" THEN
                SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; ARITH;
                         FREE_MODULE_2_COORDINATES];
                ALL_TAC] THEN
              REWRITE_TAC[HOM_MODULE_ID] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
              REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION;
                          IN_ELIM_THM; ARITH] THEN
              FIRST_ASSUM(MP_TAC o SPECL
                          [`Y0:(num->K)->num->K`; `e0:num->K`; `0`] o
                check (fun th -> is_forall(concl th) &&
                  can (find_term (fun t -> is_const t &&
                                    fst(dest_const t) = "group_module_norm"))
                                      (concl th) &&
                  length(fst(strip_forall(concl th))) = 3)) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; DISCH_THEN
                              SUBST1_TAC] THEN
            FIRST_ASSUM(MP_TAC o SPEC `e0:num->K` o check cf_check2) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC `e0:num->K` o check y0_check) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC `matrix_action k (r:H->K^2^2) s e0` o
                          check y0_check) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC
                          `matrix_action k (r:H->K^2^2) (group_pow G s 2) e0` o
                check y0_check) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC
                          `(Y0:(num->K)->num->K)
                           (matrix_action k (r:H->K^2^2) s e0)` o
                check cf_check2) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC `(Y0:(num->K)->num->K)
                                           (matrix_action k (r:H->K^2^2)
                                            (group_pow G s 2) e0)` o
                check cf_check2) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              ASM_REWRITE_TAC[] THEN
              W(fun (asl,w) ->
                let e = lhand(rand w) in
                MP_TAC(RING_RULE
                  (mk_imp(`(q:K) IN ring_carrier k`,
                          mk_eq(e, `ring_add k (ring_mul k q q)
                                      (ring_mul k (ring_of_num k 3)
                                       (ring_mul k q q)):K`))))) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
              SUBGOAL_THEN `ring_of_num k 3 = ring_0(k:K ring)` SUBST1_TAC THENL
               [ASM_SMT_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
              ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_ADD_RZERO;
                           FIELD_MUL_EQ_0];
            FIRST_X_ASSUM(MP_TAC o SPECL
                          [`ring_0 k:K`; `ring_1 k:K`; `ring_0 k:K`;
                                              `ring_0 k:K`] o
                  check (fun th -> is_forall(concl th) &&
                    can (find_term (fun t -> is_const t && fst(dest_const t) =
                                    "ring_mat2"))
                        (concl th) &&
                    can (find_term (fun t -> is_const t &&
                                      fst(dest_const t) = "RESTRICTION"))
                                        (concl th))) THEN
                REWRITE_TAC[RING_0; RING_1] THEN ANTS_TAC THENL
                 [SIMP_TAC[RING_ADD_LZERO; RING_0]; STRIP_TAC] THEN
                EXISTS_TAC
                 `RESTRICTION (group_carrier(FST(free_module k
                                                 {i:num | i < 2})))
                    (matrix_action k
                      (\g:H. ring_mat2 (ring_0 k) (ring_1 k) (ring_0 k)
                       (ring_0(k:K ring)))
                      s)` THEN
                ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
                FIRST_X_ASSUM(MP_TAC o C AP_THM `1` o
                  C AP_THM `free_module_basis (k:K ring) {i:num | i < 2} 0` o
                  check (fun th -> is_eq(concl th) &&
                    can (find_term (fun t -> is_const t &&
                                      fst(dest_const t) = "group_module_norm"))
                                        (concl th))) THEN
            ABBREV_TAC
               `Y0 = RESTRICTION
                (group_carrier(FST(free_module k {i:num | i < 2})))
                      (matrix_action k
                        (\g:H. ring_mat2 (ring_0 k) (ring_1 k) (ring_0 k)
                         (ring_0(k:K ring)))
                        s)` THEN
              ABBREV_TAC `e0 = free_module_basis (k:K ring)
                          {i:num | i < 2} 0` THEN
              SUBGOAL_THEN
               `e0 IN group_carrier(FST(free_module k {i:num | i < 2})) /\
                e0 0 = ring_1(k:K ring) /\ e0 1 = ring_0 k`
              STRIP_ASSUME_TAC THENL
               [EXPAND_TAC "e0" THEN
                SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; ARITH;
                         FREE_MODULE_2_COORDINATES];
                ALL_TAC] THEN
            REWRITE_TAC[HOM_MODULE_ID] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
              REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION;
                          IN_ELIM_THM; ARITH] THEN
              FIRST_ASSUM(MP_TAC o SPECL
                          [`Y0:(num->K)->num->K`; `e0:num->K`; `1`] o
                check (fun th -> is_forall(concl th) &&
                  can (find_term (fun t -> is_const t &&
                                    fst(dest_const t) = "group_module_norm"))
                                      (concl th) &&
                  length(fst(strip_forall(concl th))) = 3)) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; DISCH_THEN
                              SUBST1_TAC] THEN
            FIRST_ASSUM(MP_TAC o SPEC `e0:num->K` o check cf_check2) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC `e0:num->K` o check y0_check) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC `matrix_action k (r:H->K^2^2) s e0` o
                          check y0_check) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC
                          `matrix_action k (r:H->K^2^2) (group_pow G s 2) e0` o
                check y0_check) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC
                          `(Y0:(num->K)->num->K)
                           (matrix_action k (r:H->K^2^2) s e0)` o
                check cf_check2) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC `(Y0:(num->K)->num->K)
                                           (matrix_action k (r:H->K^2^2)
                                            (group_pow G s 2) e0)` o
                check cf_check2) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
              ASM_REWRITE_TAC[] THEN
            W(fun (asl,w) ->
                let e = lhand(rand w) in
                MP_TAC(RING_RULE
                  (mk_imp(`(p:K) IN ring_carrier k /\ (q:K) IN ring_carrier k /\
                           (z:K) IN ring_carrier k`,
                          mk_eq(e, `ring_add k (ring_mul k z z)
                                      (ring_mul k (ring_of_num k 3)
                                       (ring_mul k z z)):K`))))) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
            SUBGOAL_THEN `ring_of_num k 3 = ring_0(k:K ring)` SUBST1_TAC THENL
               [ASM_SMT_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
              ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_ADD_RZERO;
                           FIELD_MUL_EQ_0]]]);;

let H1_CYCLIC_3_DUAL_TRACE_ZERO = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K) s.
        field k /\ FINITE(ring_carrier k) /\ ring_char k = 3 /\
        group_homomorphism(G,general_linear_group k) r /\
        group_homomorphism(G,unit_group k) chi /\
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 3 /\
        s IN group_carrier G /\ subgroup_generated G {s} = G /\
        ~(r s = ring_matrix_1 k)
        ==> trivial_group(FST(group_cohomology G
              (dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2})))
              (hom_module_action G
                 (trace_zero_module k (free_module k {i:num | i < 2}))
                 (hom_module_action G (free_module k {i:num | i < 2})
                    (matrix_action k r) (matrix_action k r))
                 (\g. ring_mul k (chi g)))
              1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!M:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K).
       dual_module k M = hom_module k (M,(ring_additive_group k,ring_mul k))`
  ASSUME_TAC THENL [REWRITE_TAC[FORALL_PAIR_THM; dual_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G (free_module k {i:num | i < 2}) (matrix_action k r) /\
    group_module k G (trace_zero_module k (free_module k {i:num | i < 2}))
      (hom_module_action G (free_module k {i | i < 2})
         (matrix_action k r) (matrix_action k (r:H->K^2^2)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`]
        GROUP_MODULE_MATRIX_ACTION) THEN
      ASM_REWRITE_TAC[DIMINDEX_2];
      DISCH_TAC THEN MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
      ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                   FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G
      (dual_module k (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action G
         (trace_zero_module k (free_module k {i:num | i < 2}))
         (hom_module_action G (free_module k {i:num | i < 2})
            (matrix_action k r) (matrix_action k (r:H->K^2^2)))
         (\g. ring_mul k ((chi:H->K) g)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN
    ASM_SIMP_TAC[GROUP_MODULE_RING_CHARACTER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `s:H`] FINITE_CYCLIC_GROUP_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (chi:H->K)(group_mul G x y) = ring_mul k (chi x) (chi y)) /\
    chi(group_id G) = ring_1 k /\
    (!x. x IN group_carrier G ==> chi x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> (chi:H->K) g = ring_1 k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(chi:H->K) s = ring_1 k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_CUBE_EQ_1_CHAR_3 THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `group_pow G (s:H) 3 = group_id G` MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`3`; `0`] o check (is_forall o concl)) THEN
        REWRITE_TAC[group_pow; CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID; GROUP_MUL] THEN
      DISCH_THEN(MP_TAC o AP_TERM `chi:H->K`) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `group_carrier(G:H group)`)) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; GROUP_POW; RING_MUL_LID;
                                 RING_1] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `!M:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K).
       dual_module k M = hom_module k
         (M,(ring_additive_group k,ring_mul k))`]) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `{i:num | i < 2}`;
                 `matrix_action k (r:H->K^2^2)`; `chi:H->K`]
    DUAL_MODULE_TRACE_ZERO_TWIST) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL [REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
                  ALL_TAC] THEN
  ABBREV_TAC
   `f = \X:(num->K)->num->K.
          RESTRICTION
           (group_carrier(FST(trace_zero_module k
                              (free_module k {i:num | i < 2}))))
           (\Y. module_trace k (free_module k {i | i < 2}) (X o Y))` THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `!M:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K).
       dual_module k M = hom_module k
         (M,(ring_additive_group k,ring_mul k))`]) THEN
  MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_1_CYCLIC_NORMS THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `s:H`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_HOM_MODULE THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o check
      (fun th -> can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "trace_zero_module")) (concl th) &&
                 not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "hom_module")) (concl th)))) THEN
    SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(hom_module (k:K ring)
                  (free_module k {i:num | i < 2},free_module k
                   {i:num | i < 2})))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_HOM_MODULE THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE; FINITE_NUMSEG_LT];
      MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                     `IMAGE (free_module_basis (k:K ring) {i:num | i < 2})
                            {i:num | i < 2}`]
        TRACE_ZERO_MODULE) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
                   MODULE_BASIS_FREE_MODULE] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:K`,`:A`; `:H`,`:K`; `:(num->K)->num->K`,`:B`;
                           `:((num->K)->num->K)->K`,`:C`]
    GROUP_INVARIANTS_SUBSET_NORMS_ISOMORPHISM) THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
    `hom_module_action G (free_module k {i | i < 2})
       (matrix_action k r) (matrix_action k (r:H->K^2^2))`;
    `f:((num->K)->num->K)->((num->K)->num->K)->K`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `group_module_homomorphism k G
      (trace_zero_module k (free_module k {i:num | i < 2}),
       hom_module k
       (trace_zero_module k (free_module k {i:num | i < 2}),
        ring_additive_group k, ring_mul k))
      ((\g X.
            SND (trace_zero_module k (free_module k {i:num | i < 2})) (chi g)
            (hom_module_action G (free_module k {i:num | i < 2})
             (matrix_action k r) (matrix_action k r) g X)),
       hom_module_action G (trace_zero_module k (free_module k {i:num | i < 2}))
       (hom_module_action G (free_module k {i:num | i < 2}) (matrix_action k r)
       (matrix_action k (r:H->K^2^2)))
       (\g. ring_mul k ((chi:H->K) g)))
      (f:((num->K)->num->K)->((num->K)->num->K)->K)` THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:H` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `X:(num->K)->num->K` THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check
      (fun th -> can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "trace_zero_module")) (concl th) &&
                 not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "hom_module")) (concl th)))) THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`;
      `FST(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
      `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`]
     MODULE_1_SMUL)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC TRACE_ZERO_INVARIANTS_NORMS_CHAR_3 THEN
    EXISTS_TAC `s:H` THEN ASM_REWRITE_TAC[]]);;

let H1_GL2_DUAL_TRACE_ZERO_CHAR_3 = prove
 (`!(k:K ring) (H:K^2^2->bool) (chi:K^2^2->K).
        field k /\ FINITE(ring_carrier k) /\ ring_char k = 3 /\
        H subgroup_of general_linear_group k /\ FINITE H /\
        ~(9 divides CARD H) /\
        group_homomorphism
          (subgroup_generated (general_linear_group k) H,unit_group k) chi
        ==> trivial_group(FST(group_cohomology
              (subgroup_generated (general_linear_group k) H)
              (dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2})))
              (hom_module_action (subgroup_generated (general_linear_group k) H)
                 (trace_zero_module k (free_module k {i:num | i < 2}))
                 (hom_module_action
                    (subgroup_generated (general_linear_group k) H)
                    (free_module k {i:num | i < 2})
                    (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
                 (\g. ring_mul k (chi g)))
              1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `GH = subgroup_generated (general_linear_group k)
              (H:K^2^2->bool)` THEN
  SUBGOAL_THEN `group_carrier GH = (H:K^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "GH" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (GH,general_linear_group k) (\h:K^2^2. h)`
  ASSUME_TAC THENL
   [EXPAND_TAC "GH" THEN REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k GH
      (dual_module k (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action GH
         (trace_zero_module k (free_module k {i:num | i < 2}))
         (hom_module_action GH (free_module k {i:num | i < 2})
            (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
         (\g. ring_mul k ((chi:K^2^2->K) g)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_module k GH (free_module k {i:num | i < 2})
        (matrix_action k (\h:K^2^2. h))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `GH:(K^2^2)group`; `(\h:K^2^2. h)`]
        GROUP_MODULE_MATRIX_ACTION) THEN
      ASM_REWRITE_TAC[DIMINDEX_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module k GH (trace_zero_module k (free_module k {i:num | i < 2}))
        (hom_module_action GH (free_module k {i | i < 2})
           (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
      ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                   FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!M:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K).
         dual_module k M = hom_module k (M,(ring_additive_group k,ring_mul k))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FORALL_PAIR_THM; dual_module]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_RING_CHARACTER THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(GH:(K^2^2)group))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `3 divides CARD(H:K^2^2->bool)` THENL
   [ALL_TAC;
    MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[ARITH] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0]] THEN
  MP_TAC(ISPECL [`GH:(K^2^2)group`; `3`] CAUCHY_GROUP_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:K^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `P = subgroup_generated (general_linear_group k) {u:K^2^2}` THEN
  SUBGOAL_THEN `(u:K^2^2) IN H` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated GH (group_carrier P) = (P:(K^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["GH"; "P"] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED_IDEMPOT THEN
    REWRITE_TAC[SUBSET; IN_SING] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier P SUBSET (H:K^2^2->bool) /\
    group_carrier P subgroup_of (GH:(K^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `subgroup_generated (general_linear_group k) {u:K^2^2} = P`)) THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SUBSET; IN_SING] THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXPAND_TAC "GH" THEN
      REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `subgroup_generated (general_linear_group k) {u:K^2^2} = P`)) THEN
      REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(P:(K^2^2)group)) = 3` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `subgroup_generated (general_linear_group k) {u:K^2^2} = P`)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_CYCLIC_SUBGROUP_ORDER o
      lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `H:K^2^2->bool` THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `(H:K^2^2->bool) subgroup_of general_linear_group k` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `group_element_order GH (u:K^2^2) = 3` THEN
    EXPAND_TAC "GH" THEN REWRITE_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_1_RESTRICTION_UNIT_INDEX THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `group_carrier(P:(K^2^2)group)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE {left_coset (GH:(K^2^2)group) g (group_carrier P) | g IN H} /\
    CARD {left_coset (GH:(K^2^2)group) g (group_carrier P) | g IN H} * 3 =
    CARD(H:K^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`GH:(K^2^2)group`; `group_carrier(P:(K^2^2)group)`]
        LAGRANGE_THEOREM_LEFT) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
   UNDISCH_TAC `~(9 divides CARD(H:K^2^2->bool))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `CARD(H:K^2^2->bool)`)) THEN
  SPEC_TAC(`CARD {left_coset (GH:(K^2^2)group) g (group_carrier P) | g IN H}`,
           `c:num`) THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  EXISTS_TAC `d:num` THEN ASM_ARITH_TAC;
   MP_TAC(ISPECL [`k:K ring`; `P:(K^2^2)group`; `(\h:K^2^2. h)`;
                 `chi:K^2^2->K`; `u:K^2^2`] H1_CYCLIC_3_DUAL_TRACE_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `subgroup_generated (general_linear_group k) {u:K^2^2} = P`)) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `subgroup_generated GH (group_carrier P) = (P:(K^2^2)group)`)) THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `H:K^2^2->bool` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `subgroup_generated (general_linear_group k) {u:K^2^2} = P`)) THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN REWRITE_TAC[IN_SING] THEN
      UNDISCH_TAC `(H:K^2^2->bool) subgroup_of general_linear_group k` THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `subgroup_generated (general_linear_group k) {u:K^2^2} = P`)) THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET_REFL];
      DISCH_TAC THEN
      UNDISCH_TAC `group_element_order GH (u:K^2^2) = 3` THEN
      EXPAND_TAC "GH" THEN
      ASM_REWRITE_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP));
                  GROUP_ELEMENT_ORDER_ID] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
    `subgroup_generated GH (group_carrier P) = (P:(K^2^2)group)`)) THEN
  EXPAND_TAC "GH" THEN REWRITE_TAC[HOM_MODULE_ACTION_SUBGROUP_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Finite images (B3a).                                                      *)
(* For a finite H <= GL_2(k) with no common eigenvector and chi a character  *)
(* of H with chi^(p-1) = 1, 2 in its image and chi trivial on the scalars of *)
(* H, H^1(H,Ms) = 0 when p = 3 implies that 9 does not divide |H|            *)
(* (H1_GL2_DUAL_TRACE_ZERO_FINITE): p = 3 is B3b; if p does not divide |H|,  *)
(* |H| is a unit; otherwise DICKSON_GENERAL_LINEAR_SUBFIELD gives either p = *)
(* 3 or g SL_2(s) g^-1 <= H <= g k^x GL_2(s) g^-1, where chi^2 = 1, so chi = *)
(* 2 gives 4 = 1 and p = 3 again. For an abstract G with r of finite image,  *)
(* a crossed homomorphism into Ms vanishing on ker r descends to the image,  *)
(* with chi descending since it is trivial where r is scalar, and is         *)
(* principal there, hence on G                                               *)
(* (CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_FINITE_IMAGE).                     *)
(* ------------------------------------------------------------------------- *)

let H1_GL2_DUAL_TRACE_ZERO_FINITE = prove
 (`!(k:K ring) (H:K^2^2->bool) (chi:K^2^2->K).
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k = 2) /\
        H subgroup_of general_linear_group k /\ FINITE H /\
        group_homomorphism
          (subgroup_generated (general_linear_group k) H,unit_group k) chi /\
        (!h. h IN H ==> ring_pow k (chi h) (ring_char k - 1) = ring_1 k) /\
        (?h. h IN H /\ chi h = ring_of_num k 2) /\
        (!c. ring_matrix_scalar k c IN H
             ==> chi(ring_matrix_scalar k c) = ring_1 k) /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN H /\
                         ~(ring_matrix_vector_mul k h v IN
                           ring_vector_line k v)) /\
        (ring_char k = 3 ==> ~(9 divides CARD H))
        ==> trivial_group(FST(group_cohomology
              (subgroup_generated (general_linear_group k) H)
              (dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2})))
              (hom_module_action (subgroup_generated (general_linear_group k) H)
                 (trace_zero_module k (free_module k {i:num | i < 2}))
                 (hom_module_action
                    (subgroup_generated (general_linear_group k) H)
                    (free_module k {i:num | i < 2})
                    (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
                 (\g. ring_mul k (chi g)))
              1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_char(k:K ring) = 3` THENL
   [MATCH_MP_TAC H1_GL2_DUAL_TRACE_ZERO_CHAR_3 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(k:K ring))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(k:K ring) divides 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_char(k:K ring) = 1 \/ ring_char k = 2` MP_TAC THENL
     [MATCH_MP_TAC(MESON[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_1]
        `prime p /\ p divides 2 ==> p = 1 \/ p = 2`) THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  ABBREV_TAC `GH = subgroup_generated (general_linear_group k)
              (H:K^2^2->bool)` THEN
  SUBGOAL_THEN `group_carrier GH = (H:K^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "GH" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k GH
      (dual_module k (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action GH
         (trace_zero_module k (free_module k {i:num | i < 2}))
         (hom_module_action GH (free_module k {i:num | i < 2})
            (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
         (\g. ring_mul k ((chi:K^2^2->K) g)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_DUAL_TRACE_ZERO_TWIST THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "GH" THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(k:K ring) divides CARD(H:K^2^2->bool)` THENL
   [ALL_TAC;
    MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[ARITH] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0]] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:K^2^2->bool`]
         DICKSON_GENERAL_LINEAR_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:K->bool` (X_CHOOSE_THEN `g:K^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:K ring`; `H:K^2^2->bool`; `chi:K^2^2->K`; `s:K->bool`;
                 `g:K^2^2`] GENERAL_LINEAR_GROUP_CHARACTER_SQUARE_SL2) THEN
  ASM_SIMP_TAC[RING_CHAR_FINITE] THEN
  DISCH_THEN(MP_TAC o SPEC `h:K^2^2`) THEN
  ASM_SIMP_TAC[RING_POW_2; RING_OF_NUM; GSYM RING_OF_NUM_MUL] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ALL_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
    `(4 == 1) (mod p) ==> p divides 3`)) THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_3]);;

let CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_FINITE_IMAGE = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K) f.
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k = 2) /\
        group_homomorphism(G,general_linear_group k) r /\
        FINITE(IMAGE r (group_carrier G)) /\
        group_homomorphism(G,unit_group k) chi /\
        (!g. g IN group_carrier G
             ==> ring_pow k (chi g) (ring_char k - 1) = ring_1 k) /\
        (?g. g IN group_carrier G /\ chi g = ring_of_num k 2) /\
        (!g c. g IN group_carrier G /\ r g = ring_matrix_scalar k c
               ==> chi g = ring_1 k) /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?g. g IN group_carrier G /\
                         ~(ring_matrix_vector_mul k (r g) v IN
                           ring_vector_line k v)) /\
        (ring_char k = 3 ==> ~(9 divides CARD(IMAGE r (group_carrier G)))) /\
        f IN crossed_homomorphisms G
               (dual_module k
                 (trace_zero_module k (free_module k {i:num | i < 2})))
               (hom_module_action G
                  (trace_zero_module k (free_module k {i:num | i < 2}))
                  (hom_module_action G (free_module k {i:num | i < 2})
                     (matrix_action k r) (matrix_action k r))
                  (\g. ring_mul k (chi g))) /\
        (!g. g IN group_carrier G /\ r g = ring_matrix_1 k
             ==> f g = group_id(FST(dual_module k
                         (trace_zero_module k
                          (free_module k {i:num | i < 2})))))
        ==> f IN principal_crossed_homomorphisms G
               (dual_module k
                 (trace_zero_module k (free_module k {i:num | i < 2})))
               (hom_module_action G
                  (trace_zero_module k (free_module k {i:num | i < 2}))
                  (hom_module_action G (free_module k {i:num | i < 2})
                     (matrix_action k r) (matrix_action k r))
                  (\g. ring_mul k (chi g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Hs = IMAGE (r:H->K^2^2) (group_carrier G)` THEN
  SUBGOAL_THEN `(Hs:K^2^2->bool) subgroup_of general_linear_group(k:K ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Hs" THEN
    MP_TAC(ISPECL [`G:H group`; `general_linear_group(k:K ring):(K^2^2)group`;
                   `r:H->K^2^2`] SUBGROUP_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[group_image];
    ALL_TAC] THEN
  ABBREV_TAC
   `GH = subgroup_generated (general_linear_group(k:K ring))
    (Hs:K^2^2->bool)` THEN
  SUBGOAL_THEN `group_carrier GH = (Hs:K^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "GH" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_epimorphism(G,GH) (r:H->K^2^2)` ASSUME_TAC THENL
   [REWRITE_TAC[group_epimorphism] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "GH" THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th =
      `group_homomorphism(G,general_linear_group k) (r:H->K^2^2)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th =
           `group_homomorphism(G,unit_group k) (chi:H->K)`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP]) THEN
  SUBGOAL_THEN
   `!g1 g2. g1 IN group_carrier G /\ g2 IN group_carrier G /\
            (r:H->K^2^2) g1 = r g2 ==> (chi:H->K) g1 = chi g2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(chi:H->K)(group_mul G (group_inv G g1) g2) = ring_1 k`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_matrix_scalar")) (concl th))) THEN
      EXISTS_TAC `ring_1(k:K ring)` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; RING_MATRIX_SCALAR_1] THEN
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL_LINV THEN
      UNDISCH_TAC `IMAGE (r:H->K^2^2) (group_carrier G) SUBSET
                   group_carrier(general_linear_group k)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `g2 = group_mul G g1 (group_mul G (group_inv G g1) g2):H`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC(GSYM RING_MUL_RID) THEN
    UNDISCH_TAC `IMAGE (chi:H->K) (group_carrier G) SUBSET
                 {x | ring_unit k x}` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `chi' = \h:K^2^2. (chi:H->K)(@g. g IN group_carrier G /\ r g = h)` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> (chi':K^2^2->K) ((r:H->K^2^2) g) = chi g`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:H` THEN DISCH_TAC THEN EXPAND_TAC "chi'" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(@g'. g' IN group_carrier G /\ (r:H->K^2^2) g' = r x) IN
      group_carrier G /\
      r(@g'. g' IN group_carrier G /\ r g' = r x) = r x`
    STRIP_ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:H` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(GH,unit_group k) (chi':K^2^2->K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:H`,`:A`]
                 GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `r:H->K^2^2`; `chi:H->K`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (r:H->K^2^2) x IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (r:H->K^2^2) (group_carrier G) SUBSET
                 group_carrier(general_linear_group k)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> hom_module_action GH
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action GH (free_module k {i:num | i < 2})
                 (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
              (\h. ring_mul k ((chi':K^2^2->K) h)) ((r:H->K^2^2) x) =
            hom_module_action G
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i:num | i < 2})
                 (matrix_action k r) (matrix_action k r))
              (\g. ring_mul k ((chi:H->K) g)) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:H` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:((num->K)->num->K)->K` THEN
    REWRITE_TAC[hom_module_action] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `X:(num->K)->num->K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[hom_module_action; matrix_action] THEN
    EXPAND_TAC "GH" THEN REWRITE_TAC[SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(k:K ring) divides 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `prime(ring_char(k:K ring))` MP_TAC THENL
     [MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_FINITE];
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:H group`; `GH:(K^2^2)group`;
    `dual_module k (trace_zero_module (k:K ring)
                    (free_module k {i:num | i < 2}))`;
    `hom_module_action G
       (trace_zero_module k (free_module k {i:num | i < 2}))
       (hom_module_action G (free_module k {i:num | i < 2})
          (matrix_action k (r:H->K^2^2)) (matrix_action k r))
       (\g. ring_mul (k:K ring) ((chi:H->K) g))`;
    `hom_module_action GH
       (trace_zero_module k (free_module k {i:num | i < 2}))
       (hom_module_action GH (free_module k {i:num | i < 2})
          (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
       (\h. ring_mul (k:K ring) ((chi':K^2^2->K) h))`;
    `r:H->K^2^2`; `f:H->((num->K)->num->K)->K`]
   CROSSED_HOMOMORPHISMS_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_epimorphism(G,GH) (r:H->K^2^2)` THEN
    REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_DUAL_TRACE_ZERO_TWIST THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:H` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "GH" THEN
      REWRITE_TAC[SUBGROUP_GENERATED;
                  CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `trivial_group(FST(group_cohomology GH
      (dual_module k (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action GH
         (trace_zero_module k (free_module k {i:num | i < 2}))
         (hom_module_action GH (free_module k {i:num | i < 2})
            (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
         (\h. ring_mul (k:K ring) ((chi':K^2^2->K) h)))
      1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "GH" THEN MATCH_MP_TAC H1_GL2_DUAL_TRACE_ZERO_FINITE THEN
    ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `IMAGE (r:H->K^2^2) (group_carrier G) = Hs`)) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE; IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      EXISTS_TAC `g:H` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:K` THEN DISCH_THEN(X_CHOOSE_THEN `x:H` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `ring_matrix_scalar k (c:K):K^2^2`)) THEN
      ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `c:K` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `v:K^2` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:K^2` o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `GH:(K^2^2)group`;
    `dual_module k (trace_zero_module (k:K ring)
                    (free_module k {i:num | i < 2}))`;
    `hom_module_action GH
       (trace_zero_module k (free_module k {i:num | i < 2}))
       (hom_module_action GH (free_module k {i:num | i < 2})
          (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
       (\h. ring_mul (k:K ring) ((chi':K^2^2->K) h))`]
   TRIVIAL_GROUP_COHOMOLOGY_1) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_DUAL_TRACE_ZERO_TWIST THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "GH" THEN REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:H`,`:K`; `:K^2^2`,`:L`; `:K`,`:A`;
                          `:((num->K)->num->K)->K`,`:B`]
    PRINCIPAL_CROSSED_HOMOMORPHISMS_PULLBACK) THEN
  MAP_EVERY EXISTS_TAC
   [`GH:(K^2^2)group`;
    `hom_module_action GH
       (trace_zero_module k (free_module k {i:num | i < 2}))
       (hom_module_action GH (free_module k {i:num | i < 2})
          (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
       (\h. ring_mul (k:K ring) ((chi':K^2^2->K) h))`;
    `r:H->K^2^2`;
    `RESTRICTION (group_carrier(GH:(K^2^2)group))
       (\h. (f:H->((num->K)->num->K)->K)
              (@g. g IN group_carrier G /\ (r:H->K^2^2) g = h))`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET_REFL] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    UNDISCH_TAC
     `(f:H->((num->K)->num->K)->K) IN crossed_homomorphisms G
       (dual_module k (trace_zero_module k (free_module k {i:num | i < 2})))
       (hom_module_action G
          (trace_zero_module k (free_module k {i:num | i < 2}))
          (hom_module_action G (free_module k {i:num | i < 2})
             (matrix_action k (r:H->K^2^2)) (matrix_action k r))
          (\g. ring_mul (k:K ring) ((chi:H->K) g)))` THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    UNDISCH_TAC
     `RESTRICTION (group_carrier(GH:(K^2^2)group))
       (\h. (f:H->((num->K)->num->K)->K)
              (@g. g IN group_carrier G /\ (r:H->K^2^2) g = h)) IN
      crossed_homomorphisms GH
       (dual_module k (trace_zero_module k (free_module k {i:num | i < 2})))
       (hom_module_action GH
          (trace_zero_module k (free_module k {i:num | i < 2}))
          (hom_module_action GH (free_module k {i:num | i < 2})
             (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h. h)))
          (\h. ring_mul (k:K ring) ((chi':K^2^2->K) h)))` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cocycles on the kernel (B4).                                              *)
(* Under the hypotheses of B3a without the condition on chi at scalars, with *)
(* Ms^G = {0} and a set n that contains every commutator x^-1 y^-1 x y (for  *)
(* G_S, the fixer of a root of unity), a crossed homomorphism f into Ms that *)
(* is not principal has f(t) <> 0 for some t in n with r t = 1               *)
(* (CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_KERNEL). Otherwise f vanishes on g *)
(* x g^-1 x^-1 whenever r x is scalar. If chi(x) <> 1 for one such x, f is   *)
(* principal by the commutator identity; if not, f(x) is invariant, hence 0, *)
(* for every x with r x = 1, and B3a makes f principal.                      *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_KERNEL = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K) n f.
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k = 2) /\
        group_homomorphism(G,general_linear_group k) r /\
        FINITE(IMAGE r (group_carrier G)) /\
        group_homomorphism(G,unit_group k) chi /\
        (!g. g IN group_carrier G
             ==> ring_pow k (chi g) (ring_char k - 1) = ring_1 k) /\
        (?g. g IN group_carrier G /\ chi g = ring_of_num k 2) /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?g. g IN group_carrier G /\
                         ~(ring_matrix_vector_mul k (r g) v IN
                           ring_vector_line k v)) /\
        (ring_char k = 3 ==> ~(9 divides CARD(IMAGE r (group_carrier G)))) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G (group_inv G x)
                     (group_mul G (group_inv G y) (group_mul G x y)) IN n) /\
        group_invariants G
          (dual_module k
            (trace_zero_module k (free_module k {i:num | i < 2})))
          (hom_module_action G
             (trace_zero_module k (free_module k {i:num | i < 2}))
             (hom_module_action G (free_module k {i:num | i < 2})
                (matrix_action k r) (matrix_action k r))
             (\g. ring_mul k (chi g))) =
        {group_id(FST(dual_module k
           (trace_zero_module k (free_module k {i:num | i < 2}))))} /\
        f IN crossed_homomorphisms G
               (dual_module k
                 (trace_zero_module k (free_module k {i:num | i < 2})))
               (hom_module_action G
                  (trace_zero_module k (free_module k {i:num | i < 2}))
                  (hom_module_action G (free_module k {i:num | i < 2})
                     (matrix_action k r) (matrix_action k r))
                  (\g. ring_mul k (chi g))) /\
        ~(f IN principal_crossed_homomorphisms G
                 (dual_module k
                   (trace_zero_module k (free_module k {i:num | i < 2})))
                 (hom_module_action G
                    (trace_zero_module k (free_module k {i:num | i < 2}))
                    (hom_module_action G (free_module k {i:num | i < 2})
                       (matrix_action k r) (matrix_action k r))
                    (\g. ring_mul k (chi g))))
        ==> ?t. t IN group_carrier G /\ t IN n /\ r t = ring_matrix_1 k /\
                ~(f t = group_id(FST(dual_module k
                          (trace_zero_module k
                            (free_module k {i:num | i < 2})))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(k:K ring) divides 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `prime(ring_char(k:K ring))` MP_TAC THENL
     [MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_FINITE];
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`]
    GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "principal_crossed_homomorphisms")) (concl th))) THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM;
              TAUT `~(a /\ b /\ c /\ ~d) <=> a /\ b /\ c ==> d`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x z g. x IN group_carrier G /\
            (r:H->K^2^2) x = ring_matrix_scalar k z /\
            g IN group_carrier G
            ==> (f:H->((num->K)->num->K)->K)
                  (group_mul G g (group_mul G x
                     (group_mul G (group_inv G g) (group_inv G x)))) =
                group_id(FST(dual_module k
                  (trace_zero_module k (free_module k {i:num | i < 2})))) /\
                !m. m IN group_carrier(FST(dual_module k
                           (trace_zero_module k
                              (free_module k {i:num | i < 2}))))
                    ==> hom_module_action G
                          (trace_zero_module k
                             (free_module k {i:num | i < 2}))
                          (hom_module_action G
                             (free_module k {i:num | i < 2})
                             (matrix_action k r) (matrix_action k r))
                          (\g. ring_mul k ((chi:H->K) g))
                          (group_mul G g (group_mul G x
                             (group_mul G (group_inv G g) (group_inv G x))))
                          m = m`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:H`; `z:K`; `h:H`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`;
                  `x:H`; `z:K`; `h:H`]
      DUAL_TRACE_ZERO_TWIST_COMMUTATOR_SCALAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_matrix_1(k:K ring):K^2^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv G (h:H)`; `group_inv G (x:H)`] o
        check (fun th -> can (find_term ((=) `n:H->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?x z. x IN group_carrier G /\
          (r:H->K^2^2) x = ring_matrix_scalar k z /\
          ~((chi:H->K) x = ring_1 k)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x:H` (X_CHOOSE_THEN `z:K`
      STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISM_COMMUTATOR_SCALAR_PRINCIPAL THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `x:H`; `(chi:H->K) x`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
      X_GEN_TAC `m:((num->K)->num->K)->K` THEN DISCH_TAC THEN
      MATCH_MP_TAC DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR THEN
      EXISTS_TAC `z:K` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        length(fst(strip_forall(concl th))) = 3)) THEN
      EXISTS_TAC `z:K` THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_FINITE_IMAGE THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:H` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_invariants")) (concl th))) THEN
    MATCH_MP_TAC(SET_RULE `(a:X) IN s ==> s = {b} ==> a = b`) THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISM_COMMUTATOR_INVARIANT THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `m:((num->K)->num->K)->K` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`;
                    `x:H`; `ring_1 k:K`; `m:((num->K)->num->K)->K`]
        DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR) THEN
      ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(chi:H->K) x = ring_1 k` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          length(fst(strip_forall(concl th))) = 2 &&
          can (find_term ((=) `chi:H->K`)) (concl th))) THEN
        EXISTS_TAC `ring_1 k:K` THEN ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1];
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
        DISCH_THEN(MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        length(fst(strip_forall(concl th))) = 3)) THEN
      EXISTS_TAC `ring_1 k:K` THEN ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1]]]);;

(* ------------------------------------------------------------------------- *)
(* Regular elements in rank 2 (for B5). A 2 x 2 matrix is regular when its   *)
(* trace is x + y and its determinant x y with x <> y. In coordinates        *)
(* (RING_MATRIX_TRACE_DET_2, RING_MATRIX_MUL_2), a matrix commuting with a   *)
(* regular one maps each eigenvector of it into the eigenvector's line       *)
(* (RING_MATRIX_COMMUTING_EIGENVECTOR_2), so when no line is stable under    *)
(* r(H), every regular r h0 fails to commute with some r g                   *)
(* (GENERAL_LINEAR_GROUP_REGULAR_NONCOMMUTING_2). If m, n, mn and mnn all    *)
(* have discriminant 0, then tr(n)^2 (2 tr(mn) - tr(m) tr(n))^2 = 0          *)
(* (RING_MATRIX_DISCRIMINANT_PRODUCTS_2, a ring identity in the traces and   *)
(* determinants, with Cayley-Hamilton for tr(mnn)). Hence, in characteristic *)
(* not 2, if no line is stable under r(H) and every r h has split            *)
(* characteristic polynomial, some r h is regular                            *)
(* (GENERAL_LINEAR_GROUP_EXISTS_REGULAR_2), the identity being applied to a  *)
(* non-scalar n of nonzero trace and every m in r(H).                        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_COMMUTING_EIGENVECTOR_2 = prove
 (`!(k:A ring) (m:A^2^2) (a:A^2^2) x y (v:A^2).
        field k /\ ring_matrix k m /\ ring_matrix k a /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        ring_matrix_trace k m = ring_add k x y /\
        ring_vector k v /\ ~(v = lambda i. ring_0 k) /\
        ring_matrix_vector_mul k m v = (lambda i. ring_mul k x (v$i)) /\
        ring_matrix_mul k a m = ring_matrix_mul k m a
        ==> ring_matrix_vector_mul k a v IN ring_vector_line k v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A^2^2`; `m:A^2^2`] RING_MATRIX_MUL_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`; `a:A^2^2`] RING_MATRIX_MUL_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`; `v:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A^2^2`; `v:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (m:A^2^2)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (a:A^2^2)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2] o
    check (fun th -> concl th = `ring_vector k (v:A^2)`)) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  MATCH_MP_TAC RING_VECTOR_2_CROSS_EQ THEN
  ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  MAP_EVERY ABBREV_TAC
   [`m11 = (m:A^2^2)$1$1`; `m12 = (m:A^2^2)$1$2`; `m21 = (m:A^2^2)$2$1`;
    `m22 = (m:A^2^2)$2$2`; `a11 = (a:A^2^2)$1$1`; `a12 = (a:A^2^2)$1$2`;
    `a21 = (a:A^2^2)$2$1`; `a22 = (a:A^2^2)$2$2`; `v1 = (v:A^2)$1`;
    `v2 = (v:A^2)$2`] THEN
  SUBGOAL_THEN
   `~(ring_sub k m11 x = ring_0 k /\ m12 = ring_0 k /\ m21 = ring_0 k /\
      ring_sub k m22 x = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(x:A = y)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_add k x y = ring_add k m11 (m22:A)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_ADD_LCANCEL];
    ALL_TAC] THEN
  ABBREV_TAC
   `cr = ring_sub (k:A ring)
          (ring_mul k (ring_add k (ring_mul k a11 v1) (ring_mul k a12 v2)) v2)
          (ring_mul k (ring_add k (ring_mul k a21 v1)
            (ring_mul k a22 v2)) v1)` THEN
  SUBGOAL_THEN `ring_mul (k:A ring) (ring_sub k m11 x) cr =
    ring_0 k` ASSUME_TAC THENL
   [EXPAND_TAC "cr" THEN
    MATCH_MP_TAC(RING_RULE
     `(m11:A) IN ring_carrier r /\ m12 IN ring_carrier r /\
      m21 IN ring_carrier r /\ m22 IN ring_carrier r /\
      a11 IN ring_carrier r /\ a12 IN ring_carrier r /\
      a21 IN ring_carrier r /\ a22 IN ring_carrier r /\
      v1 IN ring_carrier r /\ v2 IN ring_carrier r /\ x IN ring_carrier r /\
      ring_mul r x v1 = ring_add r (ring_mul r m11 v1) (ring_mul r m12 v2) /\
      ring_mul r x v2 = ring_add r (ring_mul r m21 v1) (ring_mul r m22 v2) /\
      ring_add r (ring_mul r m11 a11) (ring_mul r m12 a21) =
      ring_add r (ring_mul r a11 m11) (ring_mul r a12 m21) /\
      ring_add r (ring_mul r m11 a12) (ring_mul r m12 a22) =
      ring_add r (ring_mul r a11 m12) (ring_mul r a12 m22) /\
      ring_add r (ring_mul r m21 a11) (ring_mul r m22 a21) =
      ring_add r (ring_mul r a21 m11) (ring_mul r a22 m21) /\
      ring_add r (ring_mul r m21 a12) (ring_mul r m22 a22) =
      ring_add r (ring_mul r a21 m12) (ring_mul r a22 m22)
      ==> ring_mul r (ring_sub r m11 x)
            (ring_sub r
              (ring_mul r (ring_add r (ring_mul r a11 v1)
                (ring_mul r a12 v2)) v2)
              (ring_mul r (ring_add r (ring_mul r a21 v1)
                (ring_mul r a22 v2)) v1)) =
          ring_0 r`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (k:A ring) m12 cr = ring_0 k` ASSUME_TAC THENL
   [EXPAND_TAC "cr" THEN
    MATCH_MP_TAC(RING_RULE
     `(m11:A) IN ring_carrier r /\ m12 IN ring_carrier r /\
      m21 IN ring_carrier r /\ m22 IN ring_carrier r /\
      a11 IN ring_carrier r /\ a12 IN ring_carrier r /\
      a21 IN ring_carrier r /\ a22 IN ring_carrier r /\
      v1 IN ring_carrier r /\ v2 IN ring_carrier r /\ x IN ring_carrier r /\
      ring_mul r x v1 = ring_add r (ring_mul r m11 v1) (ring_mul r m12 v2) /\
      ring_mul r x v2 = ring_add r (ring_mul r m21 v1) (ring_mul r m22 v2) /\
      ring_add r (ring_mul r m11 a11) (ring_mul r m12 a21) =
      ring_add r (ring_mul r a11 m11) (ring_mul r a12 m21) /\
      ring_add r (ring_mul r m11 a12) (ring_mul r m12 a22) =
      ring_add r (ring_mul r a11 m12) (ring_mul r a12 m22) /\
      ring_add r (ring_mul r m21 a11) (ring_mul r m22 a21) =
      ring_add r (ring_mul r a21 m11) (ring_mul r a22 m21) /\
      ring_add r (ring_mul r m21 a12) (ring_mul r m22 a22) =
      ring_add r (ring_mul r a21 m12) (ring_mul r a22 m22)
      ==> ring_mul r m12
            (ring_sub r
              (ring_mul r (ring_add r (ring_mul r a11 v1)
                (ring_mul r a12 v2)) v2)
              (ring_mul r (ring_add r (ring_mul r a21 v1)
                (ring_mul r a22 v2)) v1)) =
          ring_0 r`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (k:A ring) m21 cr = ring_0 k` ASSUME_TAC THENL
   [EXPAND_TAC "cr" THEN
    MATCH_MP_TAC(RING_RULE
     `(m11:A) IN ring_carrier r /\ m12 IN ring_carrier r /\
      m21 IN ring_carrier r /\ m22 IN ring_carrier r /\
      a11 IN ring_carrier r /\ a12 IN ring_carrier r /\
      a21 IN ring_carrier r /\ a22 IN ring_carrier r /\
      v1 IN ring_carrier r /\ v2 IN ring_carrier r /\ x IN ring_carrier r /\
      ring_mul r x v1 = ring_add r (ring_mul r m11 v1) (ring_mul r m12 v2) /\
      ring_mul r x v2 = ring_add r (ring_mul r m21 v1) (ring_mul r m22 v2) /\
      ring_add r (ring_mul r m11 a11) (ring_mul r m12 a21) =
      ring_add r (ring_mul r a11 m11) (ring_mul r a12 m21) /\
      ring_add r (ring_mul r m11 a12) (ring_mul r m12 a22) =
      ring_add r (ring_mul r a11 m12) (ring_mul r a12 m22) /\
      ring_add r (ring_mul r m21 a11) (ring_mul r m22 a21) =
      ring_add r (ring_mul r a21 m11) (ring_mul r a22 m21) /\
      ring_add r (ring_mul r m21 a12) (ring_mul r m22 a22) =
      ring_add r (ring_mul r a21 m12) (ring_mul r a22 m22)
      ==> ring_mul r m21
            (ring_sub r
              (ring_mul r (ring_add r (ring_mul r a11 v1)
                (ring_mul r a12 v2)) v2)
              (ring_mul r (ring_add r (ring_mul r a21 v1)
                (ring_mul r a22 v2)) v1)) =
          ring_0 r`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (k:A ring) (ring_sub k m22 x) cr =
    ring_0 k` ASSUME_TAC THENL
   [EXPAND_TAC "cr" THEN
    MATCH_MP_TAC(RING_RULE
     `(m11:A) IN ring_carrier r /\ m12 IN ring_carrier r /\
      m21 IN ring_carrier r /\ m22 IN ring_carrier r /\
      a11 IN ring_carrier r /\ a12 IN ring_carrier r /\
      a21 IN ring_carrier r /\ a22 IN ring_carrier r /\
      v1 IN ring_carrier r /\ v2 IN ring_carrier r /\ x IN ring_carrier r /\
      ring_mul r x v1 = ring_add r (ring_mul r m11 v1) (ring_mul r m12 v2) /\
      ring_mul r x v2 = ring_add r (ring_mul r m21 v1) (ring_mul r m22 v2) /\
      ring_add r (ring_mul r m11 a11) (ring_mul r m12 a21) =
      ring_add r (ring_mul r a11 m11) (ring_mul r a12 m21) /\
      ring_add r (ring_mul r m11 a12) (ring_mul r m12 a22) =
      ring_add r (ring_mul r a11 m12) (ring_mul r a12 m22) /\
      ring_add r (ring_mul r m21 a11) (ring_mul r m22 a21) =
      ring_add r (ring_mul r a21 m11) (ring_mul r a22 m21) /\
      ring_add r (ring_mul r m21 a12) (ring_mul r m22 a22) =
      ring_add r (ring_mul r a21 m12) (ring_mul r a22 m22)
      ==> ring_mul r (ring_sub r m22 x)
            (ring_sub r
              (ring_mul r (ring_add r (ring_mul r a11 v1)
                (ring_mul r a12 v2)) v2)
              (ring_mul r (ring_add r (ring_mul r a21 v1)
                (ring_mul r a22 v2)) v1)) =
          ring_0 r`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `cr = ring_0 (k:A ring)` THENL
   [UNDISCH_TAC
     `ring_sub k
       (ring_mul k (ring_add k (ring_mul k a11 v1) (ring_mul k a12 v2)) v2)
       (ring_mul k (ring_add k (ring_mul k a21 v1) (ring_mul k a22 v2)) v1) =
      (cr:A)` THEN
    ASM_REWRITE_TAC[] THEN DEEP_ASM_SIMP_TAC[RING_SUB_EQ_0; RING_ADD; RING_MUL];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_conj(dest_neg(concl th)))) THEN
    REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `ring_0 (k:A ring)` &&
      (try rand(lhand(concl th)) = `cr:A` with Failure _ -> false)))) THEN
    SUBGOAL_THEN `(cr:A) IN ring_carrier k` MP_TAC THENL
     [EXPAND_TAC "cr" THEN DEEP_ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL];
      ALL_TAC] THEN
    DEEP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB]]);;

let GENERAL_LINEAR_GROUP_REGULAR_NONCOMMUTING_2 = prove
 (`!(k:K ring) (H:G group) (r:G->K^2^2) h0 x y.
        field k /\
        group_homomorphism(H,general_linear_group k) r /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN group_carrier H /\
                         ~(ring_matrix_vector_mul k (r h) v IN
                           ring_vector_line k v)) /\
        h0 IN group_carrier H /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        ring_matrix_trace k (r h0) = ring_add k x y /\
        ring_matrix_det k (r h0) = ring_mul k x y
        ==> ?g. g IN group_carrier H /\
                ~(ring_matrix_mul k (r g) (r h0) =
                  ring_matrix_mul k (r h0) (r g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN group_carrier H ==> ring_matrix k ((r:G->K^2^2) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h0`; `x:K`]
    RING_MATRIX_2_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h0`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o C MATCH_MP
      (ASSUME `(h0:G) IN group_carrier H`)) THEN
    MATCH_MP_TAC(RING_RULE
     `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
      c IN ring_carrier k /\ d IN ring_carrier k /\
      x IN ring_carrier k /\ y IN ring_carrier k /\
      ring_add k x y = ring_add k a d /\
      ring_mul k x y = ring_sub k (ring_mul k a d) (ring_mul k b c)
      ==> ring_mul k (ring_sub k x a) (ring_sub k x d) = ring_mul k b c`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `v:K^2` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:K^2` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:G` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(ring_matrix_vector_mul k ((r:G->K^2^2) g) v IN ring_vector_line k v)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_COMMUTING_EIGENVECTOR_2 THEN
  MAP_EVERY EXISTS_TAC [`(r:G->K^2^2) h0`; `x:K`; `y:K`] THEN
  ASM_SIMP_TAC[]);;

let RING_MATRIX_DISCRIMINANT_PRODUCTS_2 = prove
 (`!(k:A ring) (m:A^2^2) (n:A^2^2).
        ring_matrix k m /\ ring_matrix k n /\
        ring_sub k (ring_pow k (ring_matrix_trace k m) 2)
          (ring_mul k (ring_of_num k 4) (ring_matrix_det k m)) = ring_0 k /\
        ring_sub k (ring_pow k (ring_matrix_trace k n) 2)
          (ring_mul k (ring_of_num k 4) (ring_matrix_det k n)) = ring_0 k /\
        ring_sub k (ring_pow k (ring_matrix_trace k (ring_matrix_mul k m n)) 2)
          (ring_mul k (ring_of_num k 4)
            (ring_matrix_det k (ring_matrix_mul k m n))) = ring_0 k /\
        ring_sub k (ring_pow k (ring_matrix_trace k
                     (ring_matrix_mul k (ring_matrix_mul k m n) n)) 2)
          (ring_mul k (ring_of_num k 4)
            (ring_matrix_det k
              (ring_matrix_mul k (ring_matrix_mul k m n) n))) = ring_0 k
        ==> ring_mul k (ring_pow k (ring_matrix_trace k n) 2)
              (ring_pow k
                (ring_sub k
                  (ring_mul k (ring_of_num k 2)
                    (ring_matrix_trace k (ring_matrix_mul k m n)))
                  (ring_mul k (ring_matrix_trace k m) (ring_matrix_trace k n)))
                2) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace k (ring_matrix_mul k (ring_matrix_mul k m n) n) =
    ring_sub k (ring_mul k (ring_matrix_trace k n)
                           (ring_matrix_trace k (ring_matrix_mul k m n)))
               (ring_mul k (ring_matrix_det k n)
                           (ring_matrix_trace k (m:A^2^2)))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_matrix_trace k
        (ring_matrix_mul k (n:A^2^2) (ring_matrix_mul k n (m:A^2^2)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC] THEN
      MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`; `ring_matrix_mul k n (n:A^2^2)`]
        RING_MATRIX_TRACE_MUL_SYM_2) THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC];
      ASM_SIMP_TAC[RING_MATRIX_TRACE_CAYLEY_HAMILTON_2] THEN
      MP_TAC(ISPECL [`k:A ring`; `n:A^2^2`; `m:A^2^2`]
        RING_MATRIX_TRACE_MUL_SYM_2) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_matrix_trace k (m:A^2^2)`;
                 `ring_matrix_det k (m:A^2^2)`; `ring_matrix_trace k (n:A^2^2)`;
                 `ring_matrix_det k (n:A^2^2)`;
                 `ring_matrix_trace k (ring_matrix_mul k (m:A^2^2) n)`]
   (RING_RULE
     `!(k:A ring) t1 d1 t2 d2 t3.
        t1 IN ring_carrier k /\ d1 IN ring_carrier k /\
        t2 IN ring_carrier k /\ d2 IN ring_carrier k /\
        t3 IN ring_carrier k /\
        ring_sub k (ring_pow k t1 2) (ring_mul k (ring_of_num k 4) d1) =
        ring_0 k /\
        ring_sub k (ring_pow k t2 2) (ring_mul k (ring_of_num k 4) d2) =
        ring_0 k /\
        ring_sub k (ring_pow k t3 2)
          (ring_mul k (ring_of_num k 4) (ring_mul k d1 d2)) = ring_0 k /\
        ring_sub k
          (ring_pow k (ring_sub k (ring_mul k t2 t3) (ring_mul k d2 t1)) 2)
          (ring_mul k (ring_of_num k 4) (ring_mul k (ring_mul k d1 d2) d2)) =
        ring_0 k
        ==> ring_mul k (ring_pow k t2 2)
              (ring_pow k (ring_sub k (ring_mul k (ring_of_num k 2) t3)
                                      (ring_mul k t1 t2)) 2) = ring_0 k`)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
  UNDISCH_TAC
   `ring_sub k
     (ring_pow k
       (ring_matrix_trace k
         (ring_matrix_mul k (ring_matrix_mul k (m:A^2^2) n) n)) 2)
     (ring_mul k (ring_of_num k 4)
       (ring_matrix_det k
         (ring_matrix_mul k (ring_matrix_mul k m (n:A^2^2)) n))) =
    ring_0 (k:A ring)` THEN
  UNDISCH_TAC
   `ring_sub k
     (ring_pow k (ring_matrix_trace k (ring_matrix_mul k (m:A^2^2) n)) 2)
     (ring_mul k (ring_of_num k 4)
       (ring_matrix_det k (ring_matrix_mul k m (n:A^2^2)))) = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL] THEN
  REWRITE_TAC[ring_matrix_trace; RING_SUM]);;

let GENERAL_LINEAR_GROUP_EXISTS_REGULAR_2 = prove
 (`!(k:K ring) (H:G group) (r:G->K^2^2).
        field k /\ ~(ring_char k = 2) /\
        group_homomorphism(H,general_linear_group k) r /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN group_carrier H /\
                         ~(ring_matrix_vector_mul k (r h) v IN
                           ring_vector_line k v)) /\
        (!h. h IN group_carrier H
             ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ring_matrix_trace k (r h) = ring_add k x y /\
                       ring_matrix_det k (r h) = ring_mul k x y)
        ==> ?h x y. h IN group_carrier H /\
                    x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
                    ring_matrix_trace k (r h) = ring_add k x y /\
                    ring_matrix_det k (r h) = ring_mul k x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ring_matrix k ((r:G->K^2^2) g) /\
            ring_unit k (ring_matrix_det k (r g))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier H /\ h IN group_carrier H
          ==> (r:G->K^2^2)(group_mul H g h) = ring_matrix_mul k (r g) (r h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 = ring_0 (k:K ring)) /\
    ~(ring_of_num k 4 = ring_0 (k:K ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_DIVPROD;
                  ARITH_RULE `4 = 2 * 2`];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H
        ==> ring_sub k (ring_pow k (ring_matrix_trace k ((r:G->K^2^2) h)) 2)
              (ring_mul k (ring_of_num k 4) (ring_matrix_det k (r h))) =
            ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:G` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:G` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:K` (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:G`; `x:K`; `y:K`] o check (fun th ->
      is_forall(concl th) && is_neg(snd(strip_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `(y:A) IN ring_carrier k
      ==> ring_sub k (ring_pow k (ring_add k y y) 2)
            (ring_mul k (ring_of_num k 4) (ring_mul k y y)) = ring_0 k`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?h1. h1 IN group_carrier H /\
         ~(((r:G->K^2^2) h1)$1$2 = ring_0 k /\ (r h1)$2$1 = ring_0 k /\
           (r h1)$1$1 = (r h1)$2$2)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(lambda i. if i =
     1 then ring_1 k else ring_0 k):K^2` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
    ANTS_TAC THENL
     [SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH;
               RING_0; RING_1] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:G` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(ring_matrix_vector_mul k ((r:G->K^2^2) h)
         (lambda i. if i = 1 then ring_1 k else ring_0 k) IN
        ring_vector_line k (lambda i. if i =
          1 then ring_1 k else ring_0 k))` THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    EXISTS_TAC `((r:G->K^2^2) h)$1$1` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:G` o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix]) THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2; RING_VECTOR_2;
                 LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_ADD_RZERO] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_ADD_LZERO; RING_0;
      RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_trace k ((r:G->K^2^2) h1) =
    ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
     FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h1:G) IN group_carrier H`) o
       check (fun th -> can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "ring_unit")) (concl th))) THEN
     FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h1:G) IN group_carrier H`) o
       check (fun th -> is_forall(concl th) &&
         can (find_term (fun t -> t =
           `ring_of_num (k:K ring) 4`)) (concl th))) THEN
     ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `ring_matrix_det k ((r:G->K^2^2) h1) IN ring_carrier k`
     MP_TAC THENL [REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
     SPEC_TAC(`ring_matrix_det k ((r:G->K^2^2) h1)`,`t:K`) THEN
     REPEAT STRIP_TAC THEN
     UNDISCH_TAC `ring_sub k (ring_pow k (ring_0 k) 2)
                    (ring_mul k (ring_of_num k 4) t) = ring_0 (k:K ring)` THEN
     ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_SUB_LZERO; RING_NEG_EQ_0;
                  RING_MUL; RING_OF_NUM; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
     DISCH_TAC THEN
     UNDISCH_TAC `ring_unit k (t:K)` THEN ASM_REWRITE_TAC[RING_UNIT_0] THEN
     ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
     REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H
        ==> ring_sub k
              (ring_mul k (ring_of_num k 2)
                (ring_matrix_trace k ((r:G->K^2^2) (group_mul H h h1))))
              (ring_mul k (ring_matrix_trace k (r h))
                          (ring_matrix_trace k (r h1))) = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:G` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h`; `(r:G->K^2^2) h1`]
      RING_MATRIX_DISCRIMINANT_PRODUCTS_2) THEN
    SUBGOAL_THEN
     `ring_matrix_mul k ((r:G->K^2^2) h) (r h1) = r(group_mul H h h1) /\
      ring_matrix_mul k (ring_matrix_mul k ((r:G->K^2^2) h) (r h1)) (r h1) =
      r(group_mul H (group_mul H h h1) h1)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `!m:K^2^2. ring_matrix_trace k m IN ring_carrier k`
    ASSUME_TAC THENL [REWRITE_TAC[ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    DEEP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                      RING_POW; RING_SUB; RING_MUL; RING_OF_NUM; ARITH_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h1:G) IN group_carrier H`) o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_unit")) (concl th))) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ring_matrix; DIMINDEX_2;
    FORALL_1_2_2]) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h1:G) IN group_carrier H`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t =
        `ring_of_num (k:K ring) 4`)) (concl th))) THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h1`] RING_MATRIX_TRACE_DET_2) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  DISCH_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`a = ((r:G->K^2^2) h1)$1$1`; `b = ((r:G->K^2^2) h1)$1$2`;
    `c = ((r:G->K^2^2) h1)$2$1`; `d = ((r:G->K^2^2) h1)$2$2`] THEN
  SUBGOAL_THEN
   `!p q u w.
      p IN ring_carrier k /\ q IN ring_carrier k /\
      u IN ring_carrier k /\ w IN ring_carrier k /\
      ring_sub k
       (ring_mul k (ring_of_num k 2)
         (ring_add k (ring_add k (ring_mul k p a) (ring_mul k q c))
                     (ring_add k (ring_mul k u b) (ring_mul k w d))))
       (ring_mul k (ring_add k p w) (ring_add k a d)) = ring_0 (k:K ring)
      ==> ring_mul k (ring_add k (ring_mul k p (ring_mul k (ring_of_num k 2) b))
                                 (ring_mul k q (ring_sub k d a)))
                     (ring_sub k d a) =
          ring_mul k (ring_add k (ring_mul k u (ring_mul k (ring_of_num k 2) b))
                                 (ring_mul k w (ring_sub k d a)))
                     (ring_mul k (ring_of_num k 2) b) /\
          ring_mul k (ring_add k (ring_mul k p (ring_sub k a d))
                                 (ring_mul k q (ring_mul k (ring_of_num k 2)
                                   c)))
                     (ring_mul k (ring_of_num k 2) c) =
          ring_mul k (ring_add k (ring_mul k u (ring_sub k a d))
                                 (ring_mul k w (ring_mul k (ring_of_num k 2)
                                   c)))
                     (ring_sub k a d)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ring_sub k (ring_pow k (ring_add k a d) 2)
       (ring_mul k (ring_of_num k 4)
       (ring_sub k (ring_mul k a d) (ring_mul k b c))) = ring_0 (k:K ring)` THEN
    UNDISCH_TAC
     `ring_sub k
       (ring_mul k (ring_of_num k 2)
         (ring_add k (ring_add k (ring_mul k p a) (ring_mul k q c))
                     (ring_add k (ring_mul k u b) (ring_mul k w d))))
       (ring_mul k (ring_add k p w) (ring_add k a d)) = ring_0 (k:K ring)` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`x:K`] `(x:K) IN ring_carrier k`))
     [`p:K`; `q:K`; `u:K`; `w:K`; `a:K`; `b:K`; `c:K`; `d:K`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k) /\
            !p q u w.
              p IN ring_carrier k /\ q IN ring_carrier k /\
              u IN ring_carrier k /\ w IN ring_carrier k /\
              ring_sub k
               (ring_mul k (ring_of_num k 2)
                 (ring_add k (ring_add k (ring_mul k p a) (ring_mul k q c))
                             (ring_add k (ring_mul k u b) (ring_mul k w d))))
               (ring_mul k (ring_add k p w) (ring_add k a d)) = ring_0 k
              ==> ring_mul k (ring_add k (ring_mul k p (v$1)) (ring_mul k q
                (v$2)))
                             (v$2) =
                  ring_mul k (ring_add k (ring_mul k u (v$1))
                    (ring_mul k w (v$2)))
                             (v$1)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `b = ring_0 (k:K ring) /\ (a:K) = d` THENL
     [EXISTS_TAC `(lambda i. if i = 1 then ring_sub k a d
                             else ring_mul k (ring_of_num k 2) c):K^2`;
      EXISTS_TAC `(lambda i. if i = 1 then ring_mul k (ring_of_num k 2) b
                             else ring_sub k d a):K^2`] THEN
    SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; LAMBDA_BETA; DIMINDEX_2;
      ARITH] THEN
    (REPEAT CONJ_TAC THENL
      [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM];
       ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM];
       ASM_SIMP_TAC[RING_SUB_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM] THEN
       ASM_SMT_TAC[];
       REPEAT STRIP_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPECL [`p:K`; `q:K`; `u:K`; `w:K`] o
         check (fun th -> is_forall(concl th) &&
           length(fst(strip_forall(concl th))) = 4)) THEN
       ASM_SIMP_TAC[]]);
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:K^2` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:G` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `~(ring_matrix_vector_mul k ((r:G->K^2^2) h0) v IN ring_vector_line k v)`
     THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  MATCH_MP_TAC RING_VECTOR_2_CROSS_EQ THEN
  ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h0:G) IN group_carrier H`) o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_unit")) (concl th))) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h0`; `v:K^2`]
    RING_MATRIX_VECTOR_MUL_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k ((r:G->K^2^2) h0)`)) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 4 &&
    can (find_term ((=) `v:K^2`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h0:G) IN group_carrier H`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
        "group_mul" with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `ring_of_num (k:K ring) 2`)) (concl th))) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `ring_matrix k ((r:G->K^2^2) h1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h0`; `(r:G->K^2^2) h1`]
    RING_MATRIX_MUL_2) THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h0`] RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h1`] RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_matrix_mul k ((r:G->K^2^2) h0) (r h1)`]
    RING_MATRIX_TRACE_DET_2) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Trace-zero matrices orthogonal to the regular elements (B5). Under the    *)
(* hypotheses of GENERAL_LINEAR_GROUP_EXISTS_REGULAR_2, a trace-zero m with  *)
(* tr(m r h) = 0 for every regular r h is 0                                  *)
(* (GENERAL_LINEAR_GROUP_REGULAR_TRACE_ORTHOGONAL_2). There are regular r h0 *)
(* and r h1 whose trace-zero parts are independent                           *)
(* (GENERAL_LINEAR_GROUP_REGULAR_INDEPENDENT_2, by RING_PARALLEL_3 and the   *)
(* trace-zero commutant RING_MATRIX_TRACE_ZERO_COMMUTANT_2). Conjugation     *)
(* preserves trace and determinant                                           *)
(* (GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET), so m is          *)
(* orthogonal to the conjugates of r h0 and r h1 too, which makes r g m a    *)
(* multiple of m r g for every g (RING_MATRIX_CONJUGATE_ORTHOGONAL_EIGEN_2,  *)
(* by RING_ORTHOGONAL_PARALLEL_3). Then det m <> 0 and each r g commutes or  *)
(* anticommutes with m (GENERAL_LINEAR_GROUP_CONJUGATION_EIGENMATRIX_2); the *)
(* r g commuting with m are scalar and r h0 anticommutes, so every r g       *)
(* commutes with r h0, against GENERAL_LINEAR_GROUP_REGULAR_NONCOMMUTING_2.  *)
(* In the form of the dual twist: module_trace k V (X o matrix_action k r g) *)
(* is the trace of mat(X) r g, mat(X) the matrix of X                        *)
(* (MODULE_TRACE_COMPOSE_MATRIX_ACTION_2), and for k finite and f a nonzero  *)
(* element of Ms there are a regular r h and a z in ad^0 fixed by the        *)
(* conjugation action of h with f z <> 0                                     *)
(* (REGULAR_COMMUTANT_NOT_IN_KERNEL_2): by B1, f = tr(X o -) with X <> 0,    *)
(* the matrix form gives a regular r h with tr(mat(X) r h) <> 0, and z = 2 r *)
(* h - tr(r h) has f z = 2 tr(mat(X) r h).                                   *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_TRACE_ZERO_COMMUTANT_2 = prove
 (`!(k:A ring) (x:A^2^2) (m:A^2^2).
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ring_matrix k x /\ ring_matrix k m /\
        ring_matrix_trace k m = ring_0 k /\
        ring_matrix_mul k x m = ring_matrix_mul k m x /\
        ~(x$1$2 = ring_0 k /\ x$2$1 = ring_0 k /\ x$1$1 = x$2$2)
        ==> ?c. c IN ring_carrier k /\
                m$1$1 = ring_mul k c (ring_sub k (x$1$1) (x$2$2)) /\
                m$1$2 = ring_mul k c (ring_mul k (ring_of_num k 2) (x$1$2)) /\
                m$2$1 = ring_mul k c (ring_mul k (ring_of_num k 2) (x$2$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (m:A^2^2)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (x:A^2^2)`)) THEN
  SUBGOAL_THEN `ring_add k ((m:A^2^2)$1$1) (m$2$2) = ring_0 k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_TRACE_DET_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k ((x:A^2^2)$1$1) ((m:A^2^2)$1$1))
                (ring_mul k (x$1$2) (m$2$1)) =
    ring_add k (ring_mul k (m$1$1) (x$1$1)) (ring_mul k (m$1$2) (x$2$1)) /\
    ring_add k (ring_mul k (x$1$1) (m$1$2)) (ring_mul k (x$1$2) (m$2$2)) =
    ring_add k (ring_mul k (m$1$1) (x$1$2)) (ring_mul k (m$1$2) (x$2$2)) /\
    ring_add k (ring_mul k (x$2$1) (m$1$1)) (ring_mul k (x$2$2) (m$2$1)) =
    ring_add k (ring_mul k (m$2$1) (x$1$1)) (ring_mul k (m$2$2) (x$2$1))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A^2^2`; `m:A^2^2`] RING_MATRIX_MUL_2) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`; `x:A^2^2`] RING_MATRIX_MUL_2) THEN
    UNDISCH_TAC
     `ring_matrix_mul k (x:A^2^2) (m:A^2^2) = ring_matrix_mul k m x` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_PARALLEL_3 THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_conj(dest_neg(concl th)) &&
      can (find_term ((=) `(x:A^2^2)$2$1`)) (concl th))) THEN
    CONV_TAC TAUT;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `ring_mul k ((x:A^2^2)$1$1) ((m:A^2^2)$1$2)`))
        (concl th))) THEN
    UNDISCH_TAC `ring_add k ((m:A^2^2)$1$1) (m$2$2) = ring_0 k` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
     [`(x:A^2^2)$1$1`; `(x:A^2^2)$1$2`; `(x:A^2^2)$2$2`;
      `(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [`(x:A^2^2)$1$1`,`a:A`; `(x:A^2^2)$1$2`,`b:A`; `(x:A^2^2)$2$2`,`d:A`;
      `(m:A^2^2)$1$1`,`p:A`; `(m:A^2^2)$1$2`,`q:A`; `(m:A^2^2)$2$2`,`s:A`] THEN
    CONV_TAC RING_RULE;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `ring_mul k ((x:A^2^2)$2$1) ((m:A^2^2)$1$1)`))
        (concl th))) THEN
    UNDISCH_TAC `ring_add k ((m:A^2^2)$1$1) (m$2$2) = ring_0 k` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
     [`(x:A^2^2)$1$1`; `(x:A^2^2)$2$1`; `(x:A^2^2)$2$2`;
      `(m:A^2^2)$1$1`; `(m:A^2^2)$2$1`; `(m:A^2^2)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [`(x:A^2^2)$1$1`,`a:A`; `(x:A^2^2)$2$1`,`c:A`; `(x:A^2^2)$2$2`,`d:A`;
      `(m:A^2^2)$1$1`,`p:A`; `(m:A^2^2)$2$1`,`r:A`; `(m:A^2^2)$2$2`,`s:A`] THEN
    CONV_TAC RING_RULE;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `ring_mul k ((x:A^2^2)$1$2) ((m:A^2^2)$2$1)`))
        (concl th))) THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
     [`(x:A^2^2)$1$1`; `(x:A^2^2)$1$2`; `(x:A^2^2)$2$1`;
      `(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [`(x:A^2^2)$1$1`,`a:A`; `(x:A^2^2)$1$2`,`b:A`; `(x:A^2^2)$2$1`,`c:A`;
      `(m:A^2^2)$1$1`,`p:A`; `(m:A^2^2)$1$2`,`q:A`; `(m:A^2^2)$2$1`,`r:A`] THEN
    CONV_TAC RING_RULE]);;

let RING_ORTHOGONAL_PARALLEL_3 = prove
 (`!(k:A ring) t1 t2 t3 s1 s2 s3 u1 u2 u3 v1 v2 v3.
        field k /\
        t1 IN ring_carrier k /\ t2 IN ring_carrier k /\ t3 IN ring_carrier k /\
        s1 IN ring_carrier k /\ s2 IN ring_carrier k /\ s3 IN ring_carrier k /\
        u1 IN ring_carrier k /\ u2 IN ring_carrier k /\ u3 IN ring_carrier k /\
        v1 IN ring_carrier k /\ v2 IN ring_carrier k /\ v3 IN ring_carrier k /\
        ~(ring_sub k (ring_mul k t2 s3) (ring_mul k t3 s2) = ring_0 k /\
          ring_sub k (ring_mul k t3 s1) (ring_mul k t1 s3) = ring_0 k /\
          ring_sub k (ring_mul k t1 s2) (ring_mul k t2 s1) = ring_0 k) /\
        ~(u1 = ring_0 k /\ u2 = ring_0 k /\ u3 = ring_0 k) /\
        ring_add k (ring_add k (ring_mul k u1 t1) (ring_mul k u2 t2))
                   (ring_mul k u3 t3) = ring_0 k /\
        ring_add k (ring_add k (ring_mul k u1 s1) (ring_mul k u2 s2))
                   (ring_mul k u3 s3) = ring_0 k /\
        ring_add k (ring_add k (ring_mul k v1 t1) (ring_mul k v2 t2))
                   (ring_mul k v3 t3) = ring_0 k /\
        ring_add k (ring_add k (ring_mul k v1 s1) (ring_mul k v2 s2))
                   (ring_mul k v3 s3) = ring_0 k
        ==> ?c. c IN ring_carrier k /\
                v1 = ring_mul k c u1 /\ v2 = ring_mul k c u2 /\
                v3 = ring_mul k c u3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w1 = ring_sub k (ring_mul k t2 s3) (ring_mul k t3 (s2:A))` THEN
  ABBREV_TAC `w2 = ring_sub k (ring_mul k t3 s1) (ring_mul k t1 (s3:A))` THEN
  ABBREV_TAC `w3 = ring_sub k (ring_mul k t1 s2) (ring_mul k t2 (s1:A))` THEN
  SUBGOAL_THEN `(w1:A) IN ring_carrier k /\ w2 IN ring_carrier k /\
                w3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w1"; "w2"; "w3"] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x1 x2 x3:A.
      x1 IN ring_carrier k /\ x2 IN ring_carrier k /\ x3 IN ring_carrier k /\
      ring_add k (ring_add k (ring_mul k x1 t1) (ring_mul k x2 t2))
                 (ring_mul k x3 t3) = ring_0 k /\
      ring_add k (ring_add k (ring_mul k x1 s1) (ring_mul k x2 s2))
                 (ring_mul k x3 s3) = ring_0 k
      ==> ?c. c IN ring_carrier k /\
              x1 = ring_mul k c w1 /\ x2 = ring_mul k c w2 /\
              x3 = ring_mul k c w3`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PARALLEL_3 THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["w1"; "w2"; "w3"] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `ring_0 (k:A ring)` &&
      can (find_term ((=) `x1:A`)) (concl th)))) THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
     [`t1:A`; `t2:A`; `t3:A`; `s1:A`; `s2:A`; `s3:A`; `x1:A`; `x2:A`;
       `x3:A`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`u1:A`; `u2:A`; `u3:A`] th) THEN
                          MP_TAC(SPECL [`v1:A`; `v2:A`; `v3:A`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RING_PARALLEL_3 THEN ASM_SIMP_TAC[RING_MUL] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
   [`a:A`; `b:A`; `w1:A`; `w2:A`; `w3:A`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE);;

let GENERAL_LINEAR_GROUP_CONJUGATION_EIGENMATRIX_2 = prove
 (`!(k:K ring) (H:G group) (r:G->K^2^2) (m:K^2^2).
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        group_homomorphism(H,general_linear_group k) r /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN group_carrier H /\
                         ~(ring_matrix_vector_mul k (r h) v IN
                           ring_vector_line k v)) /\
        ring_matrix k m /\ ring_matrix_trace k m = ring_0 k /\
        ~(m$1$1 = ring_0 k /\ m$1$2 = ring_0 k /\ m$2$1 = ring_0 k) /\
        (!g. g IN group_carrier H
             ==> ?c. c IN ring_carrier k /\
                     ring_matrix_mul k (r g) m =
                     (lambda i j. ring_mul k c
                                    ((ring_matrix_mul k m (r g))$i$j)))
        ==> ~(ring_matrix_det k m = ring_0 k) /\
            !g. g IN group_carrier H
                ==> ring_matrix_mul k (r g) m = ring_matrix_mul k m (r g) \/
                    ring_matrix_mul k (r g) m =
                    (lambda i j. ring_neg k
                                   ((ring_matrix_mul k m (r g))$i$j)) /\
                    ring_matrix_trace k (r g) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ring_matrix k ((r:G->K^2^2) g) /\
            ring_unit k (ring_matrix_det k (r g))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (m:K^2^2)`)) THEN
  SUBGOAL_THEN `ring_add k ((m:K^2^2)$1$1) (m$2$2) = ring_0 k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_TRACE_DET_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g c. g IN group_carrier H /\ c IN ring_carrier k /\
          ring_matrix_mul k ((r:G->K^2^2) g) m =
          (lambda i j. ring_mul k c ((ring_matrix_mul k m (r g))$i$j))
          ==> ring_add k (ring_mul k ((r g)$1$1) (m$1$1))
                         (ring_mul k ((r g)$1$2) (m$2$1)) =
              ring_mul k c (ring_add k (ring_mul k (m$1$1) ((r g)$1$1))
                                       (ring_mul k (m$1$2) ((r g)$2$1))) /\
              ring_add k (ring_mul k ((r g)$1$1) (m$1$2))
                         (ring_mul k ((r g)$1$2) (m$2$2)) =
              ring_mul k c (ring_add k (ring_mul k (m$1$1) ((r g)$1$2))
                                       (ring_mul k (m$1$2) ((r g)$2$2))) /\
              ring_add k (ring_mul k ((r g)$2$1) (m$1$1))
                         (ring_mul k ((r g)$2$2) (m$2$1)) =
              ring_mul k c (ring_add k (ring_mul k (m$2$1) ((r g)$1$1))
                                       (ring_mul k (m$2$2) ((r g)$2$1))) /\
              ring_add k (ring_mul k ((r g)$2$1) (m$1$2))
                         (ring_mul k ((r g)$2$2) (m$2$2)) =
              ring_mul k c (ring_add k (ring_mul k (m$2$1) ((r g)$1$2))
                                       (ring_mul k (m$2$2) ((r g)$2$2)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th))) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) g`;
      `m:K^2^2`] RING_MATRIX_MUL_2) THEN
    MP_TAC(ISPECL [`k:K ring`; `m:K^2^2`;
      `(r:G->K^2^2) g`] RING_MATRIX_MUL_2) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP RING_MATRIX_TRACE_DET_2 o
      check (fun th -> concl th = `ring_matrix k (m:K^2^2)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `?v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k) /\
              ((v$1 = (m:K^2^2)$1$1 /\ v$2 = m$2$1) \/
               (v$1 = m$1$2 /\ v$2 = m$2$2))`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `(m:K^2^2)$1$1 = ring_0 k /\ m$2$1 = ring_0 k` THENL
       [EXISTS_TAC `(lambda i. if i = 1 then (m:K^2^2)$1$2 else m$2$2):K^2` THEN
        SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; LAMBDA_BETA; DIMINDEX_2;
                 ARITH] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((m:K^2^2)$1$1 = ring_0 k /\ m$1$2 = ring_0 k /\
                       m$2$1 = ring_0 k)` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
        EXISTS_TAC `(lambda i. if i = 1 then (m:K^2^2)$1$1 else m$2$1):K^2` THEN
        SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; LAMBDA_BETA; DIMINDEX_2;
                 ARITH] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:K^2` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:G` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    MATCH_MP_TAC RING_VECTOR_2_CROSS_EQ THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g0:G) IN group_carrier H`) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th))) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) g0)`)) THEN
    ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_2] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g0:G) IN group_carrier H`) o
      check (fun th -> is_forall(concl th) &&
        (try is_exists(rand(snd(dest_forall(concl th)))) with Failure _ ->
          false) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_matrix_mul")) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g0:G`; `c:K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_sub k (ring_mul k ((m:K^2^2)$1$1) (m$2$2))
                   (ring_mul k (m$1$2) (m$2$1)) = ring_0 k` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`(m:K^2^2)$1$1`; `(m:K^2^2)$1$2`; `(m:K^2^2)$2$1`; `(m:K^2^2)$2$2`; `c:K`;
      `((r:G->K^2^2) g0)$1$1`; `((r:G->K^2^2) g0)$1$2`;
      `((r:G->K^2^2) g0)$2$1`; `((r:G->K^2^2) g0)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `g:G` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
    check (fun th -> is_forall(concl th) &&
      (try is_exists(rand(snd(dest_forall(concl th)))) with Failure _ -> false)
        &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_matrix_mul")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:G`; `c:K`] o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_unit")) (concl th))) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k ((r:G->K^2^2) g)`)) THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_mul k ((m:K^2^2)$1$1) (m$2$2))
                 (ring_mul k (m$1$2) (m$2$1)) = ring_0 k) /\
    ~(ring_sub k (ring_mul k (((r:G->K^2^2) g)$1$1) ((r g)$2$2))
                 (ring_mul k ((r g)$1$2) ((r g)$2$1)) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MATRIX_TRACE_DET_2];
      MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) g`] RING_MATRIX_TRACE_DET_2) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_unit k (ring_matrix_det k ((r:G->K^2^2) g))` THEN
      ASM_REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`m11 = (m:K^2^2)$1$1`; `m12 = (m:K^2^2)$1$2`; `m21 = (m:K^2^2)$2$1`;
    `m22 = (m:K^2^2)$2$2`; `g11 = ((r:G->K^2^2) g)$1$1`;
    `g12 = ((r:G->K^2^2) g)$1$2`; `g21 = ((r:G->K^2^2) g)$2$1`;
    `g22 = ((r:G->K^2^2) g)$2$2`] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_sub k (ring_mul k c c) (ring_1 k))
                 (ring_sub k (ring_mul k m11 m22) (ring_mul k m12 m21))) g11 =
    ring_0 (k:K ring) /\
    ring_mul k (ring_mul k (ring_sub k (ring_mul k c c) (ring_1 k))
                 (ring_sub k (ring_mul k m11 m22) (ring_mul k m12 m21))) g12 =
    ring_0 k /\
    ring_mul k (ring_mul k (ring_sub k (ring_mul k c c) (ring_1 k))
                 (ring_sub k (ring_mul k m11 m22) (ring_mul k m12 m21))) g21 =
    ring_0 k /\
    ring_mul k (ring_mul k (ring_sub k (ring_mul k c c) (ring_1 k))
                 (ring_sub k (ring_mul k m11 m22) (ring_mul k m12 m21))) g22 =
    ring_0 k`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `c:K`)) (lhand(concl th) |> K (concl th)) &&
      (try fst(dest_const(fst(strip_comb(rand(concl th))))) = "ring_mul" &&
           rator(rator(rand(concl th))) = `ring_mul (k:K ring)` &&
           rand(rator(rand(concl th))) = `c:K`
       with Failure _ -> false)))) THEN
    UNDISCH_TAC `ring_add k m11 m22 = ring_0 (k:K ring)` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`m11:K`; `m12:K`; `m21:K`; `m22:K`; `g11:K`; `g12:K`; `g21:K`; `g22:K`;
      `c:K`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k c c = ring_1 (k:K ring)` ASSUME_TAC THENL
   [ABBREV_TAC `e = ring_mul k (ring_sub k (ring_mul k c c) (ring_1 k))
                     (ring_sub k (ring_mul k m11 m22)
                       (ring_mul k m12 (m21:K)))` THEN
    SUBGOAL_THEN `(e:K) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN DEEP_ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1];
      ALL_TAC] THEN
    ASM_CASES_TAC `e = ring_0 (k:K ring)` THENL
     [UNDISCH_TAC `ring_mul k (ring_sub k (ring_mul k c c) (ring_1 k))
                     (ring_sub k (ring_mul k m11 m22) (ring_mul k m12 m21)) =
                   (e:K)` THEN
      ASM_REWRITE_TAC[] THEN
      DEEP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL; RING_1;
                        RING_SUB_EQ_0];
      UNDISCH_TAC `~(ring_sub k (ring_mul k g11 g22) (ring_mul k g12 g21) =
                     ring_0 (k:K ring))` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `ring_0 (k:K ring)` &&
        (try rand(rator(lhand(concl th))) =
          `e:K` with Failure _ -> false)))) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        can (find_term ((=) `ring_mul (k:K ring) (ring_0 k) (ring_0 k)`)) (concl
          th))) THEN
      SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `c = ring_1 (k:K ring) \/ c = ring_neg k (ring_1 k)` MP_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_sub k c (ring_1 k)) (ring_add k c (ring_1 k)) =
      ring_0 (k:K ring)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_mul k c c = ring_1 (k:K ring)` THEN
      UNDISCH_TAC `(c:K) IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_ADD; RING_1] THEN
    STRIP_TAC THENL
     [DISJ1_TAC THEN UNDISCH_TAC `ring_sub k c (ring_1 k) = ring_0 (k:K ring)`;
      DISJ2_TAC THEN UNDISCH_TAC `ring_add k c (ring_1 k) = ring_0 (k:K ring)`]
        THEN
    UNDISCH_TAC `(c:K) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> (ring_matrix_mul k (m:K^2^2) ((r:G->K^2^2) g))$i$j IN ring_carrier
            k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `m:K^2^2`;
     `(r:G->K^2^2) g`] RING_MATRIX_MUL) THEN
    ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; RING_MUL_LID];
    DISJ2_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; RING_MUL_LNEG; RING_1;
                   RING_MUL_LID];
      ALL_TAC]] THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) g`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_of_num k 2)
       (ring_sub k (ring_mul k m11 m22) (ring_mul k m12 m21)))
       (ring_add k g11 g22) = ring_0 (k:K ring)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `c = ring_neg k (ring_1 (k:K ring))`)) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      (try rator(rator(rand(concl th))) = `ring_mul (k:K ring)` &&
           rand(rator(rand(concl th))) = `ring_neg k (ring_1 (k:K ring))`
       with Failure _ -> false)))) THEN
    UNDISCH_TAC `ring_add k m11 m22 = ring_0 (k:K ring)` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`m11:K`; `m12:K`; `m21:K`; `m22:K`; `g11:K`; `g12:K`; `g21:K`;
       `g22:K`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    DEEP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB;
                      RING_OF_NUM; RING_ADD]]);;

let GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET = prove
 (`!(k:K ring) (H:G group) (r:G->K^N^N) g h.
        group_homomorphism(H,general_linear_group k) r /\
        g IN group_carrier H /\ h IN group_carrier H
        ==> ring_matrix_trace k
              (r(group_mul H (group_mul H g h) (group_inv H g))) =
            ring_matrix_trace k (r h) /\
            ring_matrix_det k
              (r(group_mul H (group_mul H g h) (group_inv H g))) =
            ring_matrix_det k (r h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(r:G->K^N^N)(group_mul H (group_mul H g h) (group_inv H g)) =
    ring_matrix_mul k (r g) (ring_matrix_mul k (r h) (ring_matrix_inv k (r g)))
      /\
    ring_matrix k (r g) /\ ring_unit k (ring_matrix_det k (r g)) /\
    ring_matrix k (r h) /\ ring_matrix k (ring_matrix_inv k (r g)) /\
    ring_matrix_mul k (r g) (ring_matrix_inv k (r g)) = ring_matrix_1 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group k:(K^N^N)group`; `(r:G->K^N^N) g`]
      GROUP_MUL_RINV) THEN
    MP_TAC(ISPECL [`general_linear_group k:(K^N^N)group`; `(r:G->K^N^N) g`]
      GROUP_INV) THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPEC `g:G` (MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
    UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^N^N)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_SMT_TAC[RING_MATRIX_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_TRACE_CONJUGATE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL] THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^N^N) g`;
                   `ring_matrix_inv k ((r:G->K^N^N) g)`] RING_MATRIX_DET_MUL)
                     THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
    MP_TAC(ISPEC `(r:G->K^N^N) h` (ISPEC `k:K ring` RING_MATRIX_DET)) THEN
    MP_TAC(ISPEC `(r:G->K^N^N) g` (ISPEC `k:K ring` RING_MATRIX_DET)) THEN
    MP_TAC(ISPEC `ring_matrix_inv k ((r:G->K^N^N) g)`
      (ISPEC `k:K ring` RING_MATRIX_DET)) THEN
    SPEC_TAC(`ring_matrix_det k (ring_matrix_inv k ((r:G->K^N^N) g))`,`c:K`)
      THEN
    SPEC_TAC(`ring_matrix_det k ((r:G->K^N^N) g)`,`a:K`) THEN
    SPEC_TAC(`ring_matrix_det k ((r:G->K^N^N) h)`,`b:K`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN
    CONV_TAC RING_RULE]);;

let GENERAL_LINEAR_GROUP_REGULAR_INDEPENDENT_2 = prove
 (`!(k:K ring) (H:G group) (r:G->K^2^2) h0 x y.
        field k /\ ~(ring_char k = 2) /\
        group_homomorphism(H,general_linear_group k) r /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN group_carrier H /\
                         ~(ring_matrix_vector_mul k (r h) v IN
                           ring_vector_line k v)) /\
        (!h. h IN group_carrier H
             ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ring_matrix_trace k (r h) = ring_add k x y /\
                       ring_matrix_det k (r h) = ring_mul k x y) /\
        h0 IN group_carrier H /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        ring_matrix_trace k (r h0) = ring_add k x y /\
        ring_matrix_det k (r h0) = ring_mul k x y
        ==> ?h1 x1 y1.
              h1 IN group_carrier H /\
              x1 IN ring_carrier k /\ y1 IN ring_carrier k /\ ~(x1 = y1) /\
              ring_matrix_trace k (r h1) = ring_add k x1 y1 /\
              ring_matrix_det k (r h1) = ring_mul k x1 y1 /\
              ~(ring_sub k (ring_mul k ((r h0)$1$2) ((r h1)$2$1))
                           (ring_mul k ((r h0)$2$1) ((r h1)$1$2)) = ring_0 k /\
                ring_sub k (ring_mul k ((r h0)$2$1)
                             (ring_sub k ((r h1)$1$1) ((r h1)$2$2)))
                           (ring_mul k (ring_sub k ((r h0)$1$1) ((r h0)$2$2))
                             ((r h1)$2$1)) = ring_0 k /\
                ring_sub k (ring_mul k (ring_sub k ((r h0)$1$1) ((r h0)$2$2))
                             ((r h1)$1$2))
                           (ring_mul k ((r h0)$1$2)
                             (ring_sub k ((r h1)$1$1) ((r h1)$2$2))) =
                               ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ring_matrix k ((r:G->K^2^2) g) /\
            ring_unit k (ring_matrix_det k (r g))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier H /\ h IN group_carrier H
          ==> (r:G->K^2^2)(group_mul H g h) = ring_matrix_mul k (r g) (r h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 = ring_0 (k:K ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h0:G) IN group_carrier H`) o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_unit")) (concl th))) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k ((r:G->K^2^2) h0)`)) THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h0`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_sub k (((r:G->K^2^2) h0)$1$1) ((r h0)$2$2) = ring_0 k /\
      (r h0)$1$2 = ring_0 k /\ (r h0)$2$1 = ring_0 k)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `~(x:K = y)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_pow k (ring_sub k x y) 2 =
      ring_0 (k:K ring)` MP_TAC THENL
     [UNDISCH_TAC `ring_sub k (((r:G->K^2^2) h0)$1$1) ((r h0)$2$2) =
       ring_0 k` THEN
      UNDISCH_TAC `((r:G->K^2^2) h0)$1$2 = ring_0 k` THEN
      UNDISCH_TAC `((r:G->K^2^2) h0)$2$1 = ring_0 k` THEN
      UNDISCH_TAC `ring_add k x y =
                   ring_add k (((r:G->K^2^2) h0)$1$1) ((r h0)$2$2)` THEN
      UNDISCH_TAC `ring_mul k x y =
                   ring_sub k (ring_mul k (((r:G->K^2^2) h0)$1$1) ((r h0)$2$2))
                              (ring_mul k ((r h0)$1$2) ((r h0)$2$1))` THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier
        k`))
       [`((r:G->K^2^2) h0)$1$1`; `((r:G->K^2^2) h0)$1$2`;
        `((r:G->K^2^2) h0)$2$1`; `((r:G->K^2^2) h0)$2$2`; `x:K`; `y:K`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_SUB_EQ_0;
        ARITH_EQ]];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`x11 = ((r:G->K^2^2) h0)$1$1`; `x12 = ((r:G->K^2^2) h0)$1$2`;
    `x21 = ((r:G->K^2^2) h0)$2$1`; `x22 = ((r:G->K^2^2) h0)$2$2`] THEN
  ABBREV_TAC
   `z0 = ring_mat2 (ring_sub k x11 x22) (ring_mul k (ring_of_num k 2) x12)
                   (ring_mul k (ring_of_num k 2) x21)
                     (ring_sub k x22 (x11:K))` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ?c. c IN ring_carrier k /\
                ring_matrix_mul k ((r:G->K^2^2) g) z0 =
                (lambda i j. ring_mul k c
                               ((ring_matrix_mul k z0 (r g))$i$j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `g:G`; `h0:G`]
      GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `h2 = group_mul H (group_mul H g h0) (group_inv H (g:G))` THEN
    SUBGOAL_THEN `(h2:G) IN group_carrier H` ASSUME_TAC THENL
     [EXPAND_TAC "h2" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k ((r:G->K^2^2) h2) (r g) =
       ring_matrix_mul k (r g) (r h0)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `group_mul H (h2:G) g = group_mul H g h0` MP_TAC THENL
       [EXPAND_TAC "h2" THEN
        MP_TAC(ISPECL [`H:G group`; `g:G`; `h0:G`] (GROUP_RULE
         `!G g h:A. g IN group_carrier G /\ h IN group_carrier G
                    ==> group_mul G (group_mul G (group_mul G g h)
                                     (group_inv G g)) g =
                        group_mul G g h`)) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o AP_TERM `r:G->K^2^2`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h2:G`; `x:K`; `y:K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      is_neg(snd(strip_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h2:G) IN group_carrier H`) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th) && is_forall(concl th)))
          THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th) && is_forall(concl th)))
          THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) h2)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) g)`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h2`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `ring_sub k x11 (x22:K)`; `x12:K`; `x21:K`;
                   `ring_sub k (((r:G->K^2^2) h2)$1$1) ((r h2)$2$2)`;
                   `((r:G->K^2^2) h2)$1$2`; `((r:G->K^2^2) h2)$2$1`]
      RING_PARALLEL_3) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `ring_sub k (ring_mul k
         (ring_sub k x11 x22) ((r:G->K^2^2) h2$1$2))
          (ring_mul k x12 (ring_sub k (r h2$1$1) (r h2$2$2))) = ring_0 k`;
        UNDISCH_TAC `ring_sub k (ring_mul k x21
          (ring_sub k ((r:G->K^2^2) h2$1$1)
          (r h2$2$2))) (ring_mul k (ring_sub k x11 x22) (r h2$2$1)) = ring_0 k`;
        UNDISCH_TAC `ring_sub k (ring_mul k x12 ((r:G->K^2^2) h2$2$1))
          (ring_mul k x21 (r h2$1$2)) = ring_0 k`] THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier
        k`))
       [`x11:K`; `x12:K`; `x21:K`; `x22:K`;
        `((r:G->K^2^2) h2)$1$1`; `((r:G->K^2^2) h2)$1$2`;
        `((r:G->K^2^2) h2)$2$1`; `((r:G->K^2^2) h2)$2$2`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC)] THEN
      EXISTS_TAC `c:K` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix k (z0:K^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "z0" THEN ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_SUB; RING_MUL;
                                        RING_OF_NUM];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_matrix_mul k ((r:G->K^2^2) h2) (r g) =
       ring_matrix_mul k (r g) (r h0)` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
    EXPAND_TAC "z0" THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      (can (find_term ((=) `((r:G->K^2^2) h2)$1$1`)) (concl th) ||
       can (find_term ((=) `((r:G->K^2^2) h2)$1$2`)) (concl th) ||
       can (find_term ((=) `((r:G->K^2^2) h2)$2$1`)) (concl th) ||
       can (find_term ((=) `((r:G->K^2^2) h2)$2$2`)) (concl th))))) THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`w:K`] `(w:K) IN ring_carrier k`))
     [`x11:K`; `x12:K`; `x21:K`; `x22:K`; `c:K`;
      `((r:G->K^2^2) h2)$1$1`; `((r:G->K^2^2) h2)$1$2`;
      `((r:G->K^2^2) h2)$2$1`; `((r:G->K^2^2) h2)$2$2`;
      `((r:G->K^2^2) g)$1$1`; `((r:G->K^2^2) g)$1$2`;
      `((r:G->K^2^2) g)$2$1`; `((r:G->K^2^2) g)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [`((r:G->K^2^2) h2)$1$1`,`y11:K`; `((r:G->K^2^2) h2)$1$2`,`y12:K`;
      `((r:G->K^2^2) h2)$2$1`,`y21:K`; `((r:G->K^2^2) h2)$2$2`,`y22:K`;
      `((r:G->K^2^2) g)$1$1`,`g11:K`; `((r:G->K^2^2) g)$1$2`,`g12:K`;
      `((r:G->K^2^2) g)$2$1`,`g21:K`; `((r:G->K^2^2) g)$2$2`,`g22:K`] THEN
    REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `z0:K^2^2`]
    GENERAL_LINEAR_GROUP_CONJUGATION_EIGENMATRIX_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "z0" THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_SUB; RING_MUL; RING_OF_NUM;
                 RING_MATRIX_TRACE_MAT2; RING_MAT2_COMPONENT] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(x11:K) IN ring_carrier k` THEN
      UNDISCH_TAC `(x22:K) IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_mul k (ring_sub k x11 x22) (ring_sub k x22 x11))
                 (ring_mul k (ring_mul k (ring_of_num k 2) x12)
                             (ring_mul k (ring_of_num k 2) x21)) =
                               ring_0 (k:K ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_matrix_det k (z0:K^2^2) = ring_0 k)` THEN
    EXPAND_TAC "z0" THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_SUB; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ring_matrix_mul k ((r:G->K^2^2) g) z0 = ring_matrix_mul k z0 (r g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_neg")) (concl th))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th) && is_forall(concl th)))
          THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) g)`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) g`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
      check (fun th -> is_forall(concl th) &&
        (try is_exists(rand(snd(dest_forall(concl th)))) with Failure _ ->
          false) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_matrix_det")) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:K` (X_CHOOSE_THEN `y2:K` STRIP_ASSUME_TAC))
      THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_0 (k:K ring)`)) THEN
    SUBGOAL_THEN `~(x2:K = y2)` ASSUME_TAC THENL
     [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      SUBGOAL_THEN `x2 = ring_0 (k:K ring)` SUBST_ALL_TAC THENL
       [SUBGOAL_THEN `ring_mul k (ring_of_num k 2) (x2:K) =
         ring_0 k` MP_TAC THENL
         [UNDISCH_TAC `ring_matrix_trace k ((r:G->K^2^2) g) =
           ring_add k x2 x2` THEN
          UNDISCH_TAC `ring_matrix_trace k ((r:G->K^2^2) g) = ring_0 k` THEN
          DISCH_THEN SUBST1_TAC THEN
          UNDISCH_TAC `(x2:K) IN ring_carrier k` THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
          ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM]];
        ALL_TAC] THEN
      UNDISCH_TAC `ring_unit k (ring_matrix_det k ((r:G->K^2^2) g))` THEN
      UNDISCH_TAC
       `ring_matrix_det k ((r:G->K^2^2) g) =
         ring_mul k (ring_0 k) (ring_0 k)` THEN
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[RING_MUL_LZERO; RING_0; RING_UNIT_0; TRIVIAL_RING_10] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:G`; `x2:K`; `y2:K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      is_neg(snd(strip_forall(concl th))))) THEN
    REWRITE_TAC[ASSUME `(g:G) IN group_carrier H`;
                ASSUME `(x2:K) IN ring_carrier k`;
                  ASSUME `(y2:K) IN ring_carrier k`;
                ASSUME `~(x2:K = y2)`;
                ASSUME `ring_matrix_trace k ((r:G->K^2^2) g) =
                  ring_add k x2 y2`;
                ASSUME `ring_matrix_det k ((r:G->K^2^2) g) =
                  ring_mul k x2 y2`] THEN
    STRIP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `ring_sub k x11 (x22:K)`; `x12:K`; `x21:K`;
                   `ring_sub k (((r:G->K^2^2) g)$1$1) ((r g)$2$2)`;
                   `((r:G->K^2^2) g)$1$2`; `((r:G->K^2^2) g)$2$1`]
      RING_PARALLEL_3) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `ring_sub k (ring_mul k
         (ring_sub k x11 x22) ((r:G->K^2^2) g$1$2))
          (ring_mul k x12 (ring_sub k (r g$1$1) (r g$2$2))) = ring_0 k`;
        UNDISCH_TAC `ring_sub k (ring_mul k x21 (ring_sub k ((r:G->K^2^2) g$1$1)
          (r g$2$2))) (ring_mul k (ring_sub k x11 x22) (r g$2$1)) = ring_0 k`;
        UNDISCH_TAC `ring_sub k (ring_mul k x12 ((r:G->K^2^2) g$2$1))
          (ring_mul k x21 (r g$1$2)) = ring_0 k`] THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier
        k`))
       [`x11:K`; `x12:K`; `x21:K`; `x22:K`;
        `((r:G->K^2^2) g)$1$1`; `((r:G->K^2^2) g)$1$2`;
        `((r:G->K^2^2) g)$2$1`; `((r:G->K^2^2) g)$2$2`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      DISCH_THEN(X_CHOOSE_THEN `l:K` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `ring_matrix k (z0:K^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "z0" THEN ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_SUB; RING_MUL;
                                        RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\a:K^2^2. a$1$1` o check (fun th ->
      is_eq(concl th) && lhand(concl th) =
        `ring_matrix_mul k ((r:G->K^2^2) g) (z0:K^2^2)`)) THEN
    REWRITE_TAC[] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
    EXPAND_TAC "z0" THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `l = ring_0 (k:K ring)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k l (ring_sub k (ring_mul k (ring_sub k x11 x22)
         (ring_sub k x22 x11))
          (ring_mul k (ring_mul k (ring_of_num k 2) x12)
                      (ring_mul k (ring_of_num k 2) x21))) = ring_0 (k:K ring)`
      MP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          can (find_term ((=) `ring_neg (k:K ring)`)) (concl th))) THEN
        UNDISCH_TAC `ring_sub k (((r:G->K^2^2) g)$1$1) ((r g)$2$2) =
                     ring_mul k l (ring_sub k x11 x22)` THEN
        UNDISCH_TAC `((r:G->K^2^2) g)$1$2 = ring_mul k l x12` THEN
        UNDISCH_TAC `((r:G->K^2^2) g)$2$1 = ring_mul k l x21` THEN
        UNDISCH_TAC `ring_add k (((r:G->K^2^2) g)$1$1) ((r g)$2$2) =
          ring_0 k` THEN
        MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier
          k`))
         [`x11:K`; `x12:K`; `x21:K`; `x22:K`; `l:K`;
          `((r:G->K^2^2) g)$1$1`; `((r:G->K^2^2) g)$1$2`;
          `((r:G->K^2^2) g)$2$1`; `((r:G->K^2^2) g)$2$2`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
        DEEP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL;
          RING_OF_NUM]];
      ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix_det k ((r:G->K^2^2) g) = ring_0 k` MP_TAC THENL
     [UNDISCH_TAC `ring_matrix_det k ((r:G->K^2^2) g) =
                   ring_sub k (ring_mul k (r g$1$1) (r g$2$2))
                              (ring_mul k (r g$1$2) (r g$2$1))` THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `ring_sub k (((r:G->K^2^2) g)$1$1) ((r g)$2$2) =
                   ring_mul k l (ring_sub k x11 x22)` THEN
      UNDISCH_TAC `((r:G->K^2^2) g)$1$2 = ring_mul k l x12` THEN
      UNDISCH_TAC `((r:G->K^2^2) g)$2$1 = ring_mul k l x21` THEN
      UNDISCH_TAC `ring_add k (((r:G->K^2^2) g)$1$1) ((r g)$2$2) =
        ring_0 k` THEN
      UNDISCH_TAC `l = ring_0 (k:K ring)` THEN
      UNDISCH_TAC `~(ring_of_num k 2 = ring_0 (k:K ring))` THEN
      UNDISCH_TAC `integral_domain (k:K ring)` THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier
        k`))
       [`x11:K`; `x12:K`; `x21:K`; `x22:K`;
        `((r:G->K^2^2) g)$1$1`; `((r:G->K^2^2) g)$1$2`;
        `((r:G->K^2^2) g)$2$1`; `((r:G->K^2^2) g)$2$2`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
       [`((r:G->K^2^2) g)$1$1`,`a:K`; `((r:G->K^2^2) g)$1$2`,`b:K`;
        `((r:G->K^2^2) g)$2$1`,`c:K`; `((r:G->K^2^2) g)$2$2`,`d:K`] THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `l = ring_0 (k:K ring)`)) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN
      SUBGOAL_THEN `a = ring_0 (k:K ring) /\ d =
        ring_0 k` STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_mul k (ring_of_num k 2) (a:K) =
         ring_0 k` MP_TAC THENL
         [UNDISCH_TAC `ring_add k a (d:K) = ring_0 k` THEN
          UNDISCH_TAC `ring_sub k a (d:K) =
                       ring_mul k (ring_0 k) (ring_sub k x11 x22)` THEN
          MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN
            ring_carrier k`))
           [`a:K`; `d:K`; `x11:K`; `x22:K`] THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
          ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM] THEN
          DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `ring_add k a (d:K) = ring_0 k` THEN
          ASM_SIMP_TAC[RING_ADD_LZERO]];
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_0]];
      DISCH_THEN(fun th ->
        UNDISCH_TAC `ring_unit k (ring_matrix_det k ((r:G->K^2^2) g))` THEN
        REWRITE_TAC[th]) THEN
      REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `h0:G`; `x:K`; `y:K`]
    GENERAL_LINEAR_GROUP_REGULAR_NONCOMMUTING_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:G` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(ring_matrix_mul k ((r:G->K^2^2) g) (r h0) =
                 ring_matrix_mul k (r h0) (r g))` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `z0:K^2^2`)) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_neg")) (concl th)) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "lambda")) (concl th)))) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_unit")) (concl th) && is_forall(concl th))) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k ((r:G->K^2^2) g)`)) THEN
  SUBGOAL_THEN `ring_matrix k (z0:K^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_SUB; RING_MUL;
                                      RING_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
  EXPAND_TAC "z0" THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b:K. a IN ring_carrier k /\ b IN ring_carrier k /\
            ring_mul k (ring_of_num k 2) (ring_sub k a b) = ring_0 k
            ==> a = b`
  (fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN
             (REPEAT CONJ_TAC THENL
              [ASM_SIMP_TAC[RING_ADD; RING_MUL];
               ASM_SIMP_TAC[RING_ADD; RING_MUL];
               REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
                 is_eq(concl th) &&
                 can (find_term ((=) `ring_of_num (k:K ring) 2`)) (concl th))))
                   THEN
               MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`]
                 `(z:K) IN ring_carrier k`))
                [`x11:K`; `x12:K`; `x21:K`; `x22:K`;
                 `((r:G->K^2^2) g)$1$1`; `((r:G->K^2^2) g)$1$2`;
                 `((r:G->K^2^2) g)$2$1`; `((r:G->K^2^2) g)$2$2`] THEN
               POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE])) THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ring_mul k (ring_of_num k 2) (ring_sub k a b) =
    ring_0 (k:K ring)` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_SUB;
    RING_SUB_EQ_0]);;

let RING_MATRIX_CONJUGATE_ORTHOGONAL_EIGEN_2 = prove
 (`!(k:A ring) (g:A^2^2) (m:A^2^2) (x0:A^2^2) (x1:A^2^2) (y0:A^2^2) (y1:A^2^2).
        field k /\
        ring_matrix k g /\ ring_matrix k m /\ ring_matrix k x0 /\
        ring_matrix k x1 /\ ring_matrix k y0 /\ ring_matrix k y1 /\
        ~(ring_matrix_det k g = ring_0 k) /\
        ring_matrix_trace k m = ring_0 k /\
        ~(m$1$1 = ring_0 k /\ m$1$2 = ring_0 k /\ m$2$1 = ring_0 k) /\
        ring_matrix_trace k (ring_matrix_mul k m x0) = ring_0 k /\
        ring_matrix_trace k (ring_matrix_mul k m x1) = ring_0 k /\
        ring_matrix_trace k (ring_matrix_mul k m y0) = ring_0 k /\
        ring_matrix_trace k (ring_matrix_mul k m y1) = ring_0 k /\
        ring_matrix_mul k g y0 = ring_matrix_mul k x0 g /\
        ring_matrix_mul k g y1 = ring_matrix_mul k x1 g /\
        ~(ring_sub k (ring_mul k (x0$1$2) (x1$2$1))
                     (ring_mul k (x0$2$1) (x1$1$2)) = ring_0 k /\
          ring_sub k (ring_mul k (x0$2$1) (ring_sub k (x1$1$1) (x1$2$2)))
                     (ring_mul k (ring_sub k (x0$1$1) (x0$2$2)) (x1$2$1)) =
          ring_0 k /\
          ring_sub k (ring_mul k (ring_sub k (x0$1$1) (x0$2$2)) (x1$1$2))
                     (ring_mul k (x0$1$2) (ring_sub k (x1$1$1) (x1$2$2))) =
          ring_0 k)
        ==> ?c. c IN ring_carrier k /\
                ring_matrix_mul k g m =
                (lambda i j. ring_mul k c ((ring_matrix_mul k m g)$i$j))`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `g11:A`; `g12:A`; `g21:A`; `g22:A`;
    `m11:A`; `m12:A`; `m21:A`; `m22:A`;
    `a11:A`; `a12:A`; `a21:A`; `a22:A`;
    `b11:A`; `b12:A`; `b21:A`; `b22:A`;
    `p11:A`; `p12:A`; `p21:A`; `p22:A`;
    `q11:A`; `q12:A`; `q21:A`; `q22:A`] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    not(try fst(dest_const(fst(strip_comb(concl th)))) =
      "IN" with Failure _ -> false) &&
    not(try fst(dest_const(fst(strip_comb(concl th)))) =
      "field" with Failure _ -> false)))) THEN
  DEEP_ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_TRACE_MAT2;
                    RING_MATRIX_DET_MAT2; RING_MAT2_EQ; RING_ADD; RING_MUL;
                    RING_SUB] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_matrix_mul"
     with Failure _ -> false)))) THEN
  REPEAT(W(fun (asl,w) ->
    let t = find_term (can (PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2)) w
      in
    MP_TAC(PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 t) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];
                    DISCH_THEN SUBST1_TAC])) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_sub k a11 (a22:A)`; `a12:A`; `a21:A`;
    `ring_sub k b11 (b22:A)`; `b12:A`; `b21:A`; `m11:A`; `m21:A`; `m12:A`;
    `ring_add k (ring_mul k (ring_add k (ring_mul k g11 m11)
      (ring_mul k g12 m21)) g22)
                (ring_mul k (ring_add k (ring_mul k g11 m12)
                  (ring_mul k g12 m22))
                            (ring_neg k (g21:A)))`;
    `ring_add k (ring_mul k (ring_add k (ring_mul k g21 m11)
      (ring_mul k g22 m21)) g22)
                (ring_mul k (ring_add k (ring_mul k g21 m12)
                  (ring_mul k g22 m22))
                            (ring_neg k (g21:A)))`;
    `ring_add k (ring_mul k (ring_add k (ring_mul k g11 m11)
      (ring_mul k g12 m21))
                            (ring_neg k (g12:A)))
                (ring_mul k (ring_add k (ring_mul k g11 m12)
                  (ring_mul k g12 m22)) g11)`]
   RING_ORTHOGONAL_PARALLEL_3) THEN
  ANTS_TAC THENL
   [DEEP_ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_NEG] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `~(m11 = ring_0 k /\ m12 = ring_0 k /\ m21 =
       ring_0 (k:A ring))` THEN
      CONV_TAC TAUT;
      UNDISCH_TAC `ring_add k (ring_add k (ring_mul k m11 a11)
        (ring_mul k m12 a21))
        (ring_add k (ring_mul k m21 a12) (ring_mul k m22 a22)) =
          ring_0 (k:A ring)` THEN
      UNDISCH_TAC `ring_add k m11 m22 = ring_0 (k:A ring)` THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier
        k`))
       [`m11:A`; `m12:A`; `m21:A`; `m22:A`; `a11:A`; `a12:A`; `a21:A`;
         `a22:A`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      UNDISCH_TAC `ring_add k (ring_add k (ring_mul k m11 b11)
        (ring_mul k m12 b21))
        (ring_add k (ring_mul k m21 b12) (ring_mul k m22 b22)) =
          ring_0 (k:A ring)` THEN
      UNDISCH_TAC `ring_add k m11 m22 = ring_0 (k:A ring)` THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier
        k`))
       [`m11:A`; `m12:A`; `m21:A`; `m22:A`; `b11:A`; `b12:A`; `b21:A`;
         `b22:A`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      UNDISCH_TAC `ring_add k (ring_add k (ring_mul k m11 p11)
        (ring_mul k m12 p21))
        (ring_add k (ring_mul k m21 p12) (ring_mul k m22 p22)) =
          ring_0 (k:A ring)` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `p11:A`)) (concl th) &&
        not(can (find_term ((=) `m11:A`)) (concl th))))) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `p22:A`)) (concl th) &&
        not(can (find_term ((=) `m11:A`)) (concl th))))) THEN
      UNDISCH_TAC `ring_add k m11 m22 = ring_0 (k:A ring)` THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier
        k`))
       [`m11:A`; `m12:A`; `m21:A`; `m22:A`; `a11:A`; `a12:A`; `a21:A`; `a22:A`;
        `g11:A`; `g12:A`; `g21:A`; `g22:A`; `p11:A`; `p12:A`; `p21:A`;
          `p22:A`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      UNDISCH_TAC `ring_add k (ring_add k (ring_mul k m11 q11)
        (ring_mul k m12 q21))
        (ring_add k (ring_mul k m21 q12) (ring_mul k m22 q22)) =
          ring_0 (k:A ring)` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `q11:A`)) (concl th) &&
        not(can (find_term ((=) `m11:A`)) (concl th))))) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `q22:A`)) (concl th) &&
        not(can (find_term ((=) `m11:A`)) (concl th))))) THEN
      UNDISCH_TAC `ring_add k m11 m22 = ring_0 (k:A ring)` THEN
      MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier
        k`))
       [`m11:A`; `m12:A`; `m21:A`; `m22:A`; `b11:A`; `b12:A`; `b21:A`; `b22:A`;
        `g11:A`; `g12:A`; `g21:A`; `g22:A`; `q11:A`; `q12:A`; `q21:A`;
          `q22:A`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `dg = ring_sub k (ring_mul k g11 g22) (ring_mul k g12 (g21:A))`
    THEN
  SUBGOAL_THEN `(dg:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "dg" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_inv k dg) (dg:A) = ring_1 k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL_LINV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (dg:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k c (ring_inv k (dg:A))` THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
  UNDISCH_TAC `ring_mul k (ring_inv k dg) (dg:A) = ring_1 k` THEN
  UNDISCH_TAC `ring_sub k (ring_mul k g11 g22) (ring_mul k g12 (g21:A)) =
    dg` THEN
  UNDISCH_TAC `ring_add k m11 m22 = ring_0 (k:A ring)` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `c:A`)) (concl th)))) THEN
  MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
   [`m11:A`; `m12:A`; `m21:A`; `m22:A`; `g11:A`; `g12:A`; `g21:A`; `g22:A`;
    `c:A`; `dg:A`; `ring_inv k (dg:A)`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`ring_inv k (dg:A)`,`i:A`) THEN GEN_TAC THEN CONV_TAC RING_RULE);;

let GENERAL_LINEAR_GROUP_REGULAR_TRACE_ORTHOGONAL_2 = prove
 (`!(k:K ring) (H:G group) (r:G->K^2^2) (m:K^2^2).
        field k /\ ~(ring_char k = 2) /\
        group_homomorphism(H,general_linear_group k) r /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN group_carrier H /\
                         ~(ring_matrix_vector_mul k (r h) v IN
                           ring_vector_line k v)) /\
        (!h. h IN group_carrier H
             ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ring_matrix_trace k (r h) = ring_add k x y /\
                       ring_matrix_det k (r h) = ring_mul k x y) /\
        ring_matrix k m /\ ring_matrix_trace k m = ring_0 k /\
        (!h x y. h IN group_carrier H /\
                 x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
                 ring_matrix_trace k (r h) = ring_add k x y /\
                 ring_matrix_det k (r h) = ring_mul k x y
                 ==> ring_matrix_trace k (ring_matrix_mul k m (r h)) =
                     ring_0 k)
        ==> m$1$1 = ring_0 k /\ m$1$2 = ring_0 k /\ m$2$1 = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ring_matrix k ((r:G->K^2^2) g) /\
            ring_unit k (ring_matrix_det k (r g))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier H /\ h IN group_carrier H
          ==> (r:G->K^2^2)(group_mul H g h) = ring_matrix_mul k (r g) (r h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,general_linear_group k) (r:G->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:K ring))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (m:K^2^2)`)) THEN
  SUBGOAL_THEN `ring_add k ((m:K^2^2)$1$1) (m$2$2) = ring_0 k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_TRACE_DET_2]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`]
    GENERAL_LINEAR_GROUP_EXISTS_REGULAR_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:G` (X_CHOOSE_THEN `x0:K`
    (X_CHOOSE_THEN `y0:K` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `h0:G`; `x0:K`; `y0:K`]
    GENERAL_LINEAR_GROUP_REGULAR_INDEPENDENT_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:G` (X_CHOOSE_THEN `x1:K`
    (X_CHOOSE_THEN `y1:K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H /\
        ring_matrix_trace k ((r:G->K^2^2) h) = ring_matrix_trace k (r h0) /\
        ring_matrix_det k (r h) = ring_matrix_det k (r h0)
        ==> ring_matrix_trace k (ring_matrix_mul k (m:K^2^2) (r h)) = ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      is_imp(snd(strip_forall(concl th))))) THEN
    MAP_EVERY EXISTS_TAC [`x0:K`; `y0:K`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H /\
        ring_matrix_trace k ((r:G->K^2^2) h) = ring_matrix_trace k (r h1) /\
        ring_matrix_det k (r h) = ring_matrix_det k (r h1)
        ==> ring_matrix_trace k (ring_matrix_mul k (m:K^2^2) (r h)) = ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      is_imp(snd(strip_forall(concl th))))) THEN
    MAP_EVERY EXISTS_TAC [`x1:K`; `y1:K`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ?c. c IN ring_carrier k /\
                ring_matrix_mul k ((r:G->K^2^2) g) m =
                (lambda i j. ring_mul k c ((ring_matrix_mul k m (r g))$i$j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `group_inv H (g:G)`;
                   `h0:G`]
      GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
    MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `group_inv H (g:G)`;
                   `h1:G`]
      GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul H g (group_mul H (group_mul H (group_inv H g) h0)
                      (group_inv H (group_inv H g))) = group_mul H h0 (g:G) /\
      group_mul H g (group_mul H (group_mul H (group_inv H g) h1)
                      (group_inv H (group_inv H g))) = group_mul H h1 (g:G)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[GROUP_INV_INV; ASSUME `(g:G) IN group_carrier H`] THEN
      CONJ_TAC THEN MATCH_MP_TAC(GROUP_RULE
       `!G g h:A.
          g IN group_carrier G /\ h IN group_carrier G
          ==> group_mul G g (group_mul G (group_mul G (group_inv G g) h) g) =
              group_mul G h g`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `hA = group_mul H (group_mul H (group_inv H g) h0)
                       (group_inv H (group_inv H (g:G)))` THEN
    ABBREV_TAC `hB = group_mul H (group_mul H (group_inv H g) h1)
                       (group_inv H (group_inv H (g:G)))` THEN
    SUBGOAL_THEN `(hA:G) IN group_carrier H /\ (hB:G) IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["hA"; "hB"] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_MATRIX_CONJUGATE_ORTHOGONAL_EIGEN_2 THEN
    MAP_EVERY EXISTS_TAC
     [`(r:G->K^2^2) h0`; `(r:G->K^2^2) h1`; `(r:G->K^2^2) hA`;
      `(r:G->K^2^2) hB`] THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_unit")) (concl th) &&
          is_forall(concl th))) THEN
      STRIP_TAC THEN
      DISCH_THEN(fun th ->
        UNDISCH_TAC `ring_unit k (ring_matrix_det k ((r:G->K^2^2) g))` THEN
        REWRITE_TAC[th]) THEN
      REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      FIRST_X_ASSUM(MP_TAC o AP_TERM `r:G->K^2^2` o check (fun th ->
        concl th = `group_mul H g (hA:G) = group_mul H h0 g`)) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o AP_TERM `r:G->K^2^2` o check (fun th ->
        concl th = `group_mul H g (hB:G) = group_mul H h1 g`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `m:K^2^2`]
    GENERAL_LINEAR_GROUP_CONJUGATION_EIGENMATRIX_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H /\
        ring_matrix_mul k ((r:G->K^2^2) g) m = ring_matrix_mul k m (r g)
        ==> (r g)$1$2 = ring_0 k /\ (r g)$2$1 = ring_0 k /\
            (r g)$1$1 = (r g)$2$2`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th) &&
        is_forall(concl th))) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) g)`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) g`; `m:K^2^2`]
      RING_MATRIX_TRACE_ZERO_COMMUTANT_2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:K` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:G) IN group_carrier H`) o
      check (fun th -> is_forall(concl th) &&
        (try is_exists(rand(snd(dest_forall(concl th))))
         with Failure _ -> false) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_matrix_det")) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:K`
      (X_CHOOSE_THEN `y2:K` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) g`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `x2:K = y2` THENL
     [UNDISCH_TAC `~(ring_matrix_det k (m:K^2^2) = ring_0 k)` THEN
      REWRITE_TAC[] THEN
      SUBST1_TAC(CONJUNCT2(MATCH_MP RING_MATRIX_TRACE_DET_2
        (ASSUME `ring_matrix k (m:K^2^2)`))) THEN
      UNDISCH_TAC `(m:K^2^2)$1$1 = ring_mul k l (ring_sub k
                     ((r:G->K^2^2) g$1$1) ((r:G->K^2^2) g$2$2))` THEN
      UNDISCH_TAC `(m:K^2^2)$1$2 = ring_mul k l (ring_mul k (ring_of_num k 2)
                     ((r:G->K^2^2) g$1$2))` THEN
      UNDISCH_TAC `(m:K^2^2)$2$1 = ring_mul k l (ring_mul k (ring_of_num k 2)
                     ((r:G->K^2^2) g$2$1))` THEN
      UNDISCH_TAC `ring_add k ((m:K^2^2)$1$1) (m$2$2) = ring_0 k` THEN
      UNDISCH_TAC `ring_add k x2 y2 =
                   ring_add k (((r:G->K^2^2) g)$1$1) ((r g)$2$2)` THEN
      UNDISCH_TAC `ring_mul k x2 y2 =
                   ring_sub k (ring_mul k (((r:G->K^2^2) g)$1$1) ((r g)$2$2))
                              (ring_mul k ((r g)$1$2) ((r g)$2$1))` THEN
      UNDISCH_TAC `x2:K = y2` THEN
      MAP_EVERY (fun t ->
        UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
       [`(m:K^2^2)$1$1`; `(m:K^2^2)$1$2`; `(m:K^2^2)$2$1`; `(m:K^2^2)$2$2`;
        `((r:G->K^2^2) g)$1$1`; `((r:G->K^2^2) g)$1$2`;
        `((r:G->K^2^2) g)$2$1`; `((r:G->K^2^2) g)$2$2`;
        `l:K`; `x2:K`; `y2:K`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`g:G`; `x2:K`; `y2:K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      is_imp(snd(strip_forall(concl th))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `m:K^2^2`; `(r:G->K^2^2) g`]
      RING_MATRIX_MUL_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBST1_TAC(CONJUNCT1(MATCH_MP RING_MATRIX_TRACE_DET_2
      (ISPECL [`k:K ring`; `m:K^2^2`; `(r:G->K^2^2) g`] RING_MATRIX_MUL))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `l = ring_0 (k:K ring)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k l (ring_pow k (ring_sub k x2 y2) 2) = ring_0 (k:K ring)`
      MP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `ring_0 (k:K ring)` &&
          can (find_term ((=) `(m:K^2^2)$2$2`)) (concl th) &&
          can (find_term ((=) `((r:G->K^2^2) g)$2$2`)) (concl th))) THEN
        UNDISCH_TAC `(m:K^2^2)$1$1 = ring_mul k l (ring_sub k
                       ((r:G->K^2^2) g$1$1) ((r:G->K^2^2) g$2$2))` THEN
        UNDISCH_TAC `(m:K^2^2)$1$2 = ring_mul k l (ring_mul k (ring_of_num k 2)
                       ((r:G->K^2^2) g$1$2))` THEN
        UNDISCH_TAC `(m:K^2^2)$2$1 = ring_mul k l (ring_mul k (ring_of_num k 2)
                       ((r:G->K^2^2) g$2$1))` THEN
        UNDISCH_TAC `ring_add k ((m:K^2^2)$1$1) (m$2$2) = ring_0 k` THEN
        UNDISCH_TAC `ring_add k x2 y2 =
                     ring_add k (((r:G->K^2^2) g)$1$1) ((r g)$2$2)` THEN
        UNDISCH_TAC `ring_mul k x2 y2 =
                     ring_sub k
                      (ring_mul k (((r:G->K^2^2) g)$1$1) ((r g)$2$2))
                      (ring_mul k ((r g)$1$2) ((r g)$2$1))` THEN
        MAP_EVERY (fun t ->
          UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
         [`(m:K^2^2)$1$1`; `(m:K^2^2)$1$2`; `(m:K^2^2)$2$1`; `(m:K^2^2)$2$2`;
          `((r:G->K^2^2) g)$1$1`; `((r:G->K^2^2) g)$1$2`;
          `((r:G->K^2^2) g)$2$1`; `((r:G->K^2^2) g)$2$2`;
          `l:K`; `x2:K`; `y2:K`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                     RING_POW; RING_SUB; RING_SUB_EQ_0; ARITH_EQ]];
      ALL_TAC] THEN
    UNDISCH_TAC `~((m:K^2^2)$1$1 = ring_0 k /\ m$1$2 = ring_0 k /\
                   m$2$1 = ring_0 k)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k ((r:G->K^2^2) h0) m =
    (lambda i j. ring_neg k ((ring_matrix_mul k m (r h0))$i$j))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h0:G) IN group_carrier H`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_neg")) (concl th))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h0:G` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `m:K^2^2`)) (concl th) &&
      (try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th)))))))
           = "/\\"
       with Failure _ -> false))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(x0:K = y0)` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(h0:G) IN group_carrier H`) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th) &&
        is_forall(concl th))) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) h0)`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:G->K^2^2) h0`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow k (ring_sub k x0 y0) 2 = ring_0 (k:K ring)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_add k x0 y0 =
                   ring_add k (((r:G->K^2^2) h0)$2$2) ((r h0)$2$2)` THEN
      UNDISCH_TAC `ring_mul k x0 y0 =
                   ring_sub k (ring_mul k (((r:G->K^2^2) h0)$2$2) ((r h0)$2$2))
                   (ring_mul k (ring_0 k) (ring_0 k))` THEN
      MAP_EVERY (fun t ->
        UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
       [`((r:G->K^2^2) h0)$2$2`; `x0:K`; `y0:K`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0;
                   RING_SUB; RING_SUB_EQ_0; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier H
        ==> ring_matrix_mul k ((r:G->K^2^2) g) (r h0) =
            ring_matrix_mul k (r h0) (r g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g0:G` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th ->
       STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(g0:G) IN group_carrier H`)) THEN
       STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(h0:G) IN group_carrier H`))) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th) &&
        is_forall(concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) g0)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:G->K^2^2) h0)`)) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g0:G) IN group_carrier H`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_neg")) (concl th))) THEN
    STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g0:G` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `m:K^2^2`)) (concl th) &&
        (try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th)))))))
             = "/\\"
         with Failure _ -> false))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
      MAP_EVERY (fun (a,b) ->
        MP_TAC(ISPECL [`k:K ring`; a; b] RING_MATRIX_MUL_2) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])])
       [`(r:G->K^2^2) g0`,`(r:G->K^2^2) h0`;
        `(r:G->K^2^2) h0`,`(r:G->K^2^2) g0`] THEN
      UNDISCH_TAC `((r:G->K^2^2) g0)$1$2 = ring_0 k` THEN
      UNDISCH_TAC `((r:G->K^2^2) g0)$2$1 = ring_0 k` THEN
      UNDISCH_TAC `((r:G->K^2^2) g0)$1$1 = (r g0)$2$2` THEN
      MAP_EVERY (fun t ->
        UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
       [`((r:G->K^2^2) g0)$1$1`; `((r:G->K^2^2) g0)$1$2`;
        `((r:G->K^2^2) g0)$2$1`; `((r:G->K^2^2) g0)$2$2`;
        `((r:G->K^2^2) h0)$1$1`; `((r:G->K^2^2) h0)$1$2`;
        `((r:G->K^2^2) h0)$2$1`; `((r:G->K^2^2) h0)$2$2`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k (ring_matrix_mul k ((r:G->K^2^2) g0) (r h0)) m =
      ring_matrix_mul k m (ring_matrix_mul k (r g0) (r h0))`
    ASSUME_TAC THENL
     [MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o
        SIMP_RULE[LAMBDA_BETA; DIMINDEX_2; ARITH] o
        REWRITE_RULE[CART_EQ; DIMINDEX_2; FORALL_1_2] o
        check (fun th -> is_eq(concl th) &&
          lhand(concl th) =
          vsubst [t,`a:K^2^2`] `ring_matrix_mul k (a:K^2^2) (m:K^2^2)`)))
       [`(r:G->K^2^2) g0`; `(r:G->K^2^2) h0`] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
      MAP_EVERY (fun (a,b) ->
        MP_TAC(ISPECL [`k:K ring`; a; b] RING_MATRIX_MUL_2) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[RING_MATRIX_MUL];
          DISCH_THEN(fun th -> REWRITE_TAC[th])])
       [`ring_matrix_mul k ((r:G->K^2^2) g0) (r h0)`,`m:K^2^2`;
        `m:K^2^2`,`ring_matrix_mul k ((r:G->K^2^2) g0) (r h0)`;
        `(r:G->K^2^2) g0`,`(r:G->K^2^2) h0`;
        `(r:G->K^2^2) g0`,`m:K^2^2`; `m:K^2^2`,`(r:G->K^2^2) g0`;
        `(r:G->K^2^2) h0`,`m:K^2^2`; `m:K^2^2`,`(r:G->K^2^2) h0`] THEN
      MAP_EVERY (fun t ->
        UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
       [`(m:K^2^2)$1$1`; `(m:K^2^2)$1$2`; `(m:K^2^2)$2$1`; `(m:K^2^2)$2$2`;
        `((r:G->K^2^2) g0)$1$1`; `((r:G->K^2^2) g0)$1$2`;
        `((r:G->K^2^2) g0)$2$1`; `((r:G->K^2^2) g0)$2$2`;
        `((r:G->K^2^2) h0)$1$1`; `((r:G->K^2^2) h0)$1$2`;
        `((r:G->K^2^2) h0)$2$1`; `((r:G->K^2^2) h0)$2$2`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_mul H (g0:G) h0` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `m:K^2^2`)) (concl th) &&
      (try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th)))))))
           = "/\\"
       with Failure _ -> false))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(g0:G) IN group_carrier H`)
              (ASSUME `(h0:G) IN group_carrier H`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_mul")) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_unit] o
      check (fun th -> concl th =
        `ring_unit k (ring_matrix_det k ((r:G->K^2^2) g0))`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:K` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `ring_mul k (ring_matrix_det k ((r:G->K^2^2) g0)) i0 = ring_1 k` THEN
    SUBST1_TAC(CONJUNCT2(MATCH_MP RING_MATRIX_TRACE_DET_2
      (ASSUME `ring_matrix k ((r:G->K^2^2) g0)`))) THEN
    UNDISCH_TAC
     `(ring_matrix_mul k ((r:G->K^2^2) g0) (r h0))$1$2 = ring_0 k` THEN
    UNDISCH_TAC
     `(ring_matrix_mul k ((r:G->K^2^2) g0) (r h0))$2$1 = ring_0 k` THEN
    UNDISCH_TAC `(ring_matrix_mul k ((r:G->K^2^2) g0) (r h0))$1$1 =
                 (ring_matrix_mul k (r g0) (r h0))$2$2` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    MAP_EVERY (fun (a,b) ->
      MP_TAC(ISPECL [`k:K ring`; a; b] RING_MATRIX_MUL_2) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])])
     [`(r:G->K^2^2) g0`,`(r:G->K^2^2) h0`;
      `(r:G->K^2^2) h0`,`(r:G->K^2^2) g0`] THEN
    MAP_EVERY (fun t ->
      UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`((r:G->K^2^2) g0)$1$1`; `((r:G->K^2^2) g0)$1$2`;
      `((r:G->K^2^2) g0)$2$1`; `((r:G->K^2^2) g0)$2$2`;
      `((r:G->K^2^2) h0)$1$1`; `((r:G->K^2^2) h0)$1$2`;
      `((r:G->K^2^2) h0)$2$1`; `((r:G->K^2^2) h0)$2$2`; `i0:K`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`; `h0:G`; `x0:K`; `y0:K`]
    GENERAL_LINEAR_GROUP_REGULAR_NONCOMMUTING_2) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let MODULE_TRACE_COMPOSE_MATRIX_ACTION_2 = prove
 (`!(k:K ring) (r:H->K^2^2) (g:H) (X:(num->K)->num->K).
        ~(ring_1 k = ring_0 k) /\ ring_matrix k (r g) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) X
        ==> module_trace k (free_module k {i:num | i < 2})
              (X o matrix_action k r g) =
            ring_matrix_trace k
             (ring_matrix_mul k
               (ring_mat2 (X(free_module_basis k {i:num | i < 2} 0) 0)
                          (X(free_module_basis k {i:num | i < 2} 1) 0)
                          (X(free_module_basis k {i:num | i < 2} 0) 1)
                          (X(free_module_basis k {i:num | i < 2} 1) 1))
               (r g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      (matrix_action (k:K ring) (r:H->K^2^2) g)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) g`]
      MODULE_HOMOMORPHISM_MATRIX_SHIFT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; matrix_action];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      ((X:(num->K)->num->K) o matrix_action (k:K ring) (r:H->K^2^2) g)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (k:K ring) {i:num | i < 2}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
         ==> (X:(num->K)->num->K) x IN
             group_carrier(FST(free_module k {i:num | i < 2}))) /\
    (!x i. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
           i < 2 ==> x i IN ring_carrier k) /\
    (!v. matrix_action (k:K ring) (r:H->K^2^2) g v IN
         group_carrier(FST(free_module k {i:num | i < 2}))) /\
    free_module_basis k {i:num | i < 2} 0 IN
    group_carrier(FST(free_module k {i:num | i < 2})) /\
    free_module_basis k {i:num | i < 2} 1 IN
    group_carrier(FST(free_module k {i:num | i < 2}))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
      MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `g:H`]
        MATRIX_ACTION_IN_FREE_MODULE) THEN
      REWRITE_TAC[DIMINDEX_2];
      MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
      MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x j. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
          j < 2
          ==> (X:(num->K)->num->K) x j =
              ring_add k
               (ring_mul k (x 0) (X (free_module_basis k {i:num | i < 2} 0) j))
               (ring_mul k (x 1) (X (free_module_basis k {i:num | i < 2} 1) j))`
  (LABEL_TAC "coord") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `X:(num->K)->num->K`;
                   `x:num->K`; `j:num`]
      FREE_MODULE_ENDOMORPHISM_COORDINATE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
      `\i:num. ring_mul k ((x:num->K) i)
         ((X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) j)`]
      RING_SUM_LT_2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k ((r:H->K^2^2) g)`)) THEN
  SUBGOAL_THEN
   `!i j. i < 2 /\ j < 2
          ==> (X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) j IN
              ring_carrier k`
  (LABEL_TAC "memX") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 0 \/ i = 1` MP_TAC THENL
     [ASM_ARITH_TAC; STRIP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`;
                 `(X:(num->K)->num->K) o
                  matrix_action (k:K ring) (r:H->K^2^2) g`]
    FREE_MODULE_TRACE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`k:K ring`;
    `\i:num. (X:(num->K)->num->K)
       (matrix_action (k:K ring) (r:H->K^2^2) g
          (free_module_basis k {i:num | i < 2} i)) i`] RING_SUM_LT_2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`]; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun (t,j) ->
    USE_THEN "coord" (MP_TAC o SPECL [t; j]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC])
   [`matrix_action (k:K ring) (r:H->K^2^2) g
       (free_module_basis k {i:num | i < 2} 0)`,`0`;
    `matrix_action (k:K ring) (r:H->K^2^2) g
       (free_module_basis k {i:num | i < 2} 1)`,`1`] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:K ring`; `r:H->K^2^2`; `g:H`;
                   `((r:H->K^2^2) g)$1$1`; `((r:H->K^2^2) g)$1$2`;
                   `((r:H->K^2^2) g)$2$1`; `((r:H->K^2^2) g)$2$2`; t]
      MATRIX_ACTION_MAT2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND];
      DISCH_THEN(fun th -> REWRITE_TAC[th])])
   [`free_module_basis (k:K ring) {i:num | i < 2} 0`;
    `free_module_basis (k:K ring) {i:num | i < 2} 1`] THEN
  SIMP_TAC[CONJUNCT1 FREE_MODULE_2_COORDINATES; ARITH] THEN
  MP_TAC(ISPECL [`k:K ring`;
    `ring_mat2 ((X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0)
               (X(free_module_basis k {i:num | i < 2} 1) 0)
               (X(free_module_basis k {i:num | i < 2} 0) 1)
               (X(free_module_basis k {i:num | i < 2} 1) 1)`;
    `(r:H->K^2^2) g`] RING_MATRIX_MUL_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT CONJ_TAC THEN
    USE_THEN "memX" MATCH_MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC] THEN
  SUBST1_TAC(CONJUNCT1(MATCH_MP RING_MATRIX_TRACE_DET_2
    (ISPECL [`k:K ring`;
      `ring_mat2 ((X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0)
                 (X(free_module_basis k {i:num | i < 2} 1) 0)
                 (X(free_module_basis k {i:num | i < 2} 0) 1)
                 (X(free_module_basis k {i:num | i < 2} 1) 1)`;
      `(r:H->K^2^2) g`] RING_MATRIX_MUL))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0 IN
    ring_carrier k /\
    X(free_module_basis k {i:num | i < 2} 1) 0 IN ring_carrier k /\
    X(free_module_basis k {i:num | i < 2} 0) 1 IN ring_carrier k /\
    X(free_module_basis k {i:num | i < 2} 1) 1 IN ring_carrier k`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "memX" MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
   [`((r:H->K^2^2) g)$1$1`; `((r:H->K^2^2) g)$1$2`;
    `((r:H->K^2^2) g)$2$1`; `((r:H->K^2^2) g)$2$2`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  MAP_EVERY (fun (i,j,v) -> SPEC_TAC(mk_comb(mk_comb(`X:(num->K)->num->K`,
     mk_comb(`free_module_basis (k:K ring) {i:num | i < 2}`, i)), j), v))
   [`0`,`0`,`x11:K`; `1`,`0`,`x12:K`; `0`,`1`,`x21:K`; `1`,`1`,`x22:K`] THEN
  CONV_TAC RING_RULE);;

let REGULAR_COMMUTANT_NOT_IN_KERNEL_2 = prove
 (`!(k:K ring) (H:G group) (r:G->K^2^2) (f:((num->K)->num->K)->K).
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k = 2) /\
        group_homomorphism(H,general_linear_group k) r /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN group_carrier H /\
                         ~(ring_matrix_vector_mul k (r h) v IN
                           ring_vector_line k v)) /\
        (!h. h IN group_carrier H
             ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ring_matrix_trace k (r h) = ring_add k x y /\
                       ring_matrix_det k (r h) = ring_mul k x y) /\
        f IN group_carrier(FST(dual_module k
               (trace_zero_module k (free_module k {i:num | i < 2})))) /\
        ~(f = group_id(FST(dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2})))))
        ==> ?h x y z.
              h IN group_carrier H /\
              x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
              ring_matrix_trace k (r h) = ring_add k x y /\
              ring_matrix_det k (r h) = ring_mul k x y /\
              z IN group_carrier(FST(trace_zero_module k
                                       (free_module k {i:num | i < 2}))) /\
              hom_module_action H (free_module k {i:num | i < 2})
                (matrix_action k r) (matrix_action k r) h z = z /\
              ~(f z = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_char(k:K ring) divides 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `prime(ring_char(k:K ring))` MP_TAC THENL
     [MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_FINITE];
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:K ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k H (free_module k {i:num | i < 2})
      (matrix_action (k:K ring) (r:G->K^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `{i:num | i < 2}`;
                 `matrix_action (k:K ring) (r:G->K^2^2)`;
                 `\g:G. ring_1 (k:K ring)`]
    DUAL_MODULE_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RING_1] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ghom")
      (CONJUNCTS_THEN2 (LABEL_TAC "img") (K ALL_TAC))))) THEN
  USE_THEN "img" (MP_TAC o SPEC `f:((num->K)->num->K)->K` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K`
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  ABBREV_TAC
   `b = IMAGE (free_module_basis (k:K ring) {i:num | i < 2})
              {i:num | i < 2}` THEN
  SUBGOAL_THEN
   `FINITE(b:(num->K)->bool) /\
    module_basis k (free_module k {i:num | i < 2}) b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_FREE_MODULE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `b:(num->K)->bool`] TRACE_ZERO_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Y. Y IN group_carrier(FST(trace_zero_module k
                                 (free_module k {i:num | i < 2})))
        ==> (f:((num->K)->num->K)->K) Y =
            module_trace k (free_module k {i:num | i < 2})
              ((X:(num->K)->num->K) o Y)`
  (LABEL_TAC "fX") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV)
      [SYM th]) o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `f:((num->K)->num->K)->K`)) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((X:(num->K)->num->K) =
      group_id(FST(trace_zero_module k (free_module k {i:num | i < 2}))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((f:((num->K)->num->K)->K) =
        group_id(FST(dual_module k
          (trace_zero_module k (free_module k {i:num | i < 2})))))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "ghom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `f:((num->K)->num->K)->K`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(X:(num->K)->num->K) IN
    EXTENSIONAL(group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))) /\
    module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      (X:(num->K)->num->K) /\
    module_trace k (free_module k {i:num | i < 2}) X = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(X:(num->K)->num->K) IN
      group_carrier(FST(trace_zero_module k
                          (free_module k {i:num | i < 2})))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 /\ j < 2
          ==> (X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) j IN
              ring_carrier k`
  (LABEL_TAC "memX") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < 2}` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> aconv (concl th) `module_homomorphism k
        (free_module k {i:num | i < 2},free_module k {i | i < 2})
        (X:(num->K)->num->K)`)) THEN
    MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k ((X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
               (X (free_module_basis k {i:num | i < 2} 1) 1) = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `X:(num->K)->num->K`]
      FREE_MODULE_TRACE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `\i:num. (X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) i`]
      RING_SUM_LT_2) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "memX" MATCH_MP_TAC THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0 =
      ring_0 k /\
      X (free_module_basis k {i:num | i < 2} 1) 0 = ring_0 k /\
      X (free_module_basis k {i:num | i < 2} 0) 1 = ring_0 k)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC
     `~((X:(num->K)->num->K) =
        group_id(FST(trace_zero_module k
                       (free_module k {i:num | i < 2}))))` THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[HOM_MODULE_ID] THEN
    MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `X:(num->K)->num->K`;
      `RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
         (\x. group_id(FST(free_module k {i:num | i < 2})))`]
      HOM_MODULE_FREE_MODULE_EQ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM];
        MP_TAC(ISPEC `FST(hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))`
          GROUP_ID) THEN
        REWRITE_TAC[HOM_MODULE_ID]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!j. j < 2 ==> free_module_basis k {i:num | i < 2} j IN
                    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_OPERATIONS; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(i = 0 \/ i = 1) /\ (j = 0 \/ j = 1)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a d:A. a IN ring_carrier r /\ d IN ring_carrier r /\
                ring_add r a d = ring_0 r /\ a = ring_0 r
                ==> d = ring_0 r`) THEN
    EXISTS_TAC
     `(X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0` THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "memX" MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix k
     (ring_mat2 ((X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0)
                (X(free_module_basis k {i:num | i < 2} 1) 0)
                (X(free_module_basis k {i:num | i < 2} 0) 1)
                (X(free_module_basis k {i:num | i < 2} 1) 1)) /\
    ring_matrix_trace k
     (ring_mat2 ((X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0)
                (X(free_module_basis k {i:num | i < 2} 1) 0)
                (X(free_module_basis k {i:num | i < 2} 0) 1)
                (X(free_module_basis k {i:num | i < 2} 1) 1)) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_TRACE_MAT2;
                 ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `H:G group`; `r:G->K^2^2`;
    `ring_mat2 ((X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0)
               (X(free_module_basis k {i:num | i < 2} 1) 0)
               (X(free_module_basis k {i:num | i < 2} 0) 1)
               (X(free_module_basis k {i:num | i < 2} 1) 1)`]
    GENERAL_LINEAR_GROUP_REGULAR_TRACE_ORTHOGONAL_2) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:G` (X_CHOOSE_THEN `x:K`
    (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ring_matrix k ((r:G->K^2^2) h)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k ((r:G->K^2^2) h)`)) THEN
  ABBREV_TAC
   `Z = ring_mat2 (ring_sub k (((r:G->K^2^2) h)$1$1) ((r h)$2$2))
                  (ring_mul k (ring_of_num k 2) ((r h)$1$2))
                  (ring_mul k (ring_of_num k 2) ((r h)$2$1))
                  (ring_sub k ((r h)$2$2) ((r h)$1$1))` THEN
  SUBGOAL_THEN `ring_matrix k (Z:K^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_SUB; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k ((r:G->K^2^2) h) Z = ring_matrix_mul k Z (r h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    MAP_EVERY (fun (a,b) ->
      MP_TAC(ISPECL [`k:K ring`; a; b] RING_MATRIX_MUL_2) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])])
     [`(r:G->K^2^2) h`,`Z:K^2^2`; `Z:K^2^2`,`(r:G->K^2^2) h`] THEN
    EXPAND_TAC "Z" THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`((r:G->K^2^2) h)$1$1`; `((r:G->K^2^2) h)$1$2`;
      `((r:G->K^2^2) h)$2$1`; `((r:G->K^2^2) h)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      (matrix_action (k:K ring) (\u:G. (Z:K^2^2)) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `Z:K^2^2`] MODULE_HOMOMORPHISM_MATRIX_SHIFT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; matrix_action];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> matrix_action k (r:G->K^2^2) h
              (matrix_action k (\u:G. (Z:K^2^2)) h w) =
            matrix_action k (\u:G. Z) h (matrix_action k r h w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    MP_TAC(ISPECL [`k:K ring`; `w:num->K`]
      (INST_TYPE [`:2`,`:N`] SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE)) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace k (free_module k {i:num | i < 2})
      (matrix_action (k:K ring) (\u:G. (Z:K^2^2)) h) = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `\u:G. (Z:K^2^2)`; `h:G`; `\x:num->K. x`]
      MODULE_TRACE_COMPOSE_MATRIX_ACTION_2) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CONJUNCT1 FREE_MODULE_2_COORDINATES; ARITH] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_1_MAT2; RING_MATRIX_MUL_LID] THEN
    EXPAND_TAC "Z" THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_SUB] THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`((r:G->K^2^2) h)$1$1`; `((r:G->K^2^2) h)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace k (free_module k {i:num | i < 2})
      ((X:(num->K)->num->K) o matrix_action (k:K ring) (\u:G. (Z:K^2^2)) h) =
    ring_mul k (ring_of_num k 2)
      (ring_matrix_trace k
        (ring_matrix_mul k
          (ring_mat2 (X(free_module_basis k {i:num | i < 2} 0) 0)
                     (X(free_module_basis k {i:num | i < 2} 1) 0)
                     (X(free_module_basis k {i:num | i < 2} 0) 1)
                     (X(free_module_basis k {i:num | i < 2} 1) 1))
          ((r:G->K^2^2) h)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `\u:G. (Z:K^2^2)`; `h:G`; `X:(num->K)->num->K`]
      MODULE_TRACE_COMPOSE_MATRIX_ACTION_2) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY (fun b -> SUBST1_TAC(CONJUNCT1(MATCH_MP RING_MATRIX_TRACE_DET_2
      (ISPECL [`k:K ring`;
        `ring_mat2
          ((X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0)
          (X(free_module_basis k {i:num | i < 2} 1) 0)
          (X(free_module_basis k {i:num | i < 2} 0) 1)
          (X(free_module_basis k {i:num | i < 2} 1) 1)`; b]
        RING_MATRIX_MUL))))
     [`Z:K^2^2`; `(r:G->K^2^2) h`] THEN
    MAP_EVERY (fun b ->
      MP_TAC(ISPECL [`k:K ring`;
        `ring_mat2
          ((X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0)
          (X(free_module_basis k {i:num | i < 2} 1) 0)
          (X(free_module_basis k {i:num | i < 2} 0) 1)
          (X(free_module_basis k {i:num | i < 2} 1) 1)`; b]
        RING_MATRIX_MUL_2) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])])
     [`Z:K^2^2`; `(r:G->K^2^2) h`] THEN
    EXPAND_TAC "Z" THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN
     `(X:(num->K)->num->K)(free_module_basis k {i:num | i < 2} 0) 0 IN
      ring_carrier k /\
      X(free_module_basis k {i:num | i < 2} 1) 0 IN ring_carrier k /\
      X(free_module_basis k {i:num | i < 2} 0) 1 IN ring_carrier k /\
      X(free_module_basis k {i:num | i < 2} 1) 1 IN ring_carrier k`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "memX" MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_add k
       ((X:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
       (X (free_module_basis k {i:num | i < 2} 1) 1) = ring_0 k` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`((r:G->K^2^2) h)$1$1`; `((r:G->K^2^2) h)$1$2`;
      `((r:G->K^2^2) h)$2$1`; `((r:G->K^2^2) h)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MAP_EVERY (fun (i,j,v) -> SPEC_TAC(mk_comb(mk_comb(`X:(num->K)->num->K`,
       mk_comb(`free_module_basis (k:K ring) {i:num | i < 2}`, i)), j), v))
     [`0`,`0`,`x11:K`; `1`,`0`,`x12:K`; `0`,`1`,`x21:K`; `1`,`1`,`x22:K`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ABBREV_TAC
   `z = RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
          (matrix_action k (\u:G. (Z:K^2^2)) h)` THEN
  SUBGOAL_THEN
   `(z:(num->K)->num->K) IN
    EXTENSIONAL(group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))) /\
    module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2}) z /\
    module_trace k (free_module k {i:num | i < 2}) z = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN; MODULE_FREE_MODULE];
      TRANS_TAC EQ_TRANS
       `module_trace k (free_module k {i:num | i < 2})
          (matrix_action (k:K ring) (\u:G. (Z:K^2^2)) h)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_TRACE_EQ THEN SIMP_TAC[RESTRICTION];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(num->K)->num->K) IN
    group_carrier(FST(trace_zero_module k (free_module k {i:num | i < 2})))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:G`; `x:K`; `y:K`; `z:(num->K)->num->K`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[hom_module_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `matrix_action k (r:G->K^2^2) (group_inv H h) v IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `matrix_action k (r:G->K^2^2) (group_mul H h (group_inv H h)) v` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((num->K)->num->K)->K) z =
    module_trace k (free_module k {i:num | i < 2})
      ((X:(num->K)->num->K) o matrix_action (k:K ring) (\u:G. (Z:K^2^2)) h)`
  SUBST1_TAC THENL
   [USE_THEN "fX" (fun th -> SIMP_TAC[th; ASSUME
      `(z:(num->K)->num->K) IN
       group_carrier(FST(trace_zero_module k
                           (free_module k {i:num | i < 2})))`]) THEN
    MATCH_MP_TAC MODULE_TRACE_EQ THEN EXPAND_TAC "z" THEN
    SIMP_TAC[o_THM; RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; ring_matrix_trace;
               RING_SUM] THEN
  ASM_REWRITE_TAC[GSYM ring_matrix_trace]);;

(* ------------------------------------------------------------------------- *)
(* Irreducibility on a normal subgroup with cyclic quotient, and the seed    *)
(* (B6a). In span form, absolute irreducibility leaves no line stable        *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2, with the linearity of    *)
(* ring_sum in RING_SUM_LINEAR_4). A 2 x 2 matrix with three distinct        *)
(* invariant lines is scalar (RING_MATRIX_2_THREE_FIXED_LINES). Clifford's   *)
(* step: for n normal in G, G generated by n and one g0 whose characteristic *)
(* polynomial splits, if no line is stable under r(G), nor under r(u) for a  *)
(* subgroup u of index 2, then none is stable under r(n)                     *)
(* (GENERAL_LINEAR_GROUP_NORMAL_CYCLIC_NO_LINE_2): if r(n) fixes every line, *)
(* an eigenvector of r g0 spans a G-stable line; otherwise a line stable     *)
(* under r(n) has a G-orbit of size 2, whose stabilizer has index 2          *)
(* (ORBIT_STABILIZER_GEN). The seed: for n with chi = 1 on n, no line stable *)
(* under r(n), split characteristic polynomials on n, and t in n with r t =  *)
(* 1 and c t <> 0 (B4's output), some s in n has r s regular and c s not of  *)
(* the form acts s m - m (CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_SEED): B5    *)
(* with f = c t gives h and z, and s = h if (c h) z <> 0 and s = t h         *)
(* otherwise, since acts s fixes the value at z of every element of Ms.      *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_LINEAR_4 = prove
 (`!r (s:K->bool) (f1:K->A) f2 f3 f4 a1 a2 a3 a4.
        FINITE s /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a3 IN ring_carrier r /\ a4 IN ring_carrier r /\
        (!x. x IN s
             ==> f1 x IN ring_carrier r /\ f2 x IN ring_carrier r /\
                 f3 x IN ring_carrier r /\ f4 x IN ring_carrier r)
        ==> ring_sum r s
             (\x. ring_add r
                   (ring_add r
                     (ring_add r (ring_mul r a1 (f1 x)) (ring_mul r a2 (f2 x)))
                     (ring_mul r a3 (f3 x)))
                   (ring_mul r a4 (f4 x))) =
            ring_add r
             (ring_add r
               (ring_add r (ring_mul r a1 (ring_sum r s f1))
                           (ring_mul r a2 (ring_sum r s f2)))
               (ring_mul r a3 (ring_sum r s f3)))
             (ring_mul r a4 (ring_sum r s f4))`,
  REPEAT STRIP_TAC THEN
  DEEP_ASM_SIMP_TAC[RING_SUM_ADD; RING_SUM_LMUL; RING_ADD; RING_MUL]);;

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2 = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2).
        field k /\
        group_homomorphism(G,general_linear_group k) r /\
        absolutely_irreducible_group_module k G
          (free_module k {i | i < dimindex(:2)}) (matrix_action k r)
        ==> !v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                    ==> ?g. g IN group_carrier G /\
                            ~(ring_matrix_vector_mul k (r g) v IN
                              ring_vector_line k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v:K^2` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`]
    ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix k ((r:H->K^2^2) g) /\
            ring_sub k
              (ring_mul k ((v:K^2)$1) ((ring_matrix_vector_mul k (r g) v)$2))
              (ring_mul k (v$2) ((ring_matrix_vector_mul k (r g) v)$1)) =
            ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix k ((r:H->K^2^2) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
    ASM_REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC `ring_vector k (v:K^2)` THEN REWRITE_TAC[RING_VECTOR_2] THEN
    STRIP_TAC THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`(v:K^2)$1`; `(v:K^2)$2`; `c:K`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:K^2^2.
      ring_matrix k m
      ==> ring_sub k
            (ring_mul k ((v:K^2)$1) ((ring_matrix_vector_mul k m v)$2))
            (ring_mul k (v$2) ((ring_matrix_vector_mul k m v)$1)) = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:K^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:K^2^2` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_sum")) (concl th))) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:H->bool` (X_CHOOSE_THEN `c:H->K`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span")))))) THEN
    UNDISCH_TAC `ring_vector k (v:K^2)` THEN REWRITE_TAC[RING_VECTOR_2] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. g IN s
          ==> (c:H->K) g IN ring_carrier k /\
              ((r:H->K^2^2) g)$1$1 IN ring_carrier k /\
              ((r:H->K^2^2) g)$1$2 IN ring_carrier k /\
              ((r:H->K^2^2) g)$2$1 IN ring_carrier k /\
              ((r:H->K^2^2) g)$2$2 IN ring_carrier k /\
              ring_matrix k (r g) /\
              ring_sub k
               (ring_mul k ((v:K^2)$1)
                  ((ring_matrix_vector_mul k (r g) v)$2))
               (ring_mul k (v$2) ((ring_matrix_vector_mul k (r g) v)$1)) =
              ring_0 k`
    (LABEL_TAC "gs") THENL
     [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        C MATCH_MP (ASSUME `(g:H) IN group_carrier G`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `group_carrier(G:H group)`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_sub")) (concl th))) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
        GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
          concl th = `ring_matrix k ((r:H->K^2^2) g)`)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `m:K^2^2`; `v:K^2`]
      RING_MATRIX_VECTOR_MUL_2) THEN
    ASM_REWRITE_TAC[RING_VECTOR_2] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "span" (fun th -> SIMP_TAC[th; ARITH]) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:K ring`; `s:H->bool`;
      `\g:H. ring_mul k ((c:H->K) g) (((r:H->K^2^2) g)$2$1)`;
      `\g:H. ring_mul k ((c:H->K) g) (((r:H->K^2^2) g)$2$2)`;
      `\g:H. ring_mul k ((c:H->K) g) (((r:H->K^2^2) g)$1$1)`;
      `\g:H. ring_mul k ((c:H->K) g) (((r:H->K^2^2) g)$1$2)`;
      `ring_mul k ((v:K^2)$1) (v$1)`; `ring_mul k ((v:K^2)$1) (v$2)`;
      `ring_neg k (ring_mul k ((v:K^2)$2) (v$1))`;
      `ring_neg k (ring_mul k ((v:K^2)$2) (v$2))`] RING_SUM_LINEAR_4)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_NEG] THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      USE_THEN "gs" (MP_TAC o SPEC `g:H`) THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN (mk_eq(lhs(concl th),`ring_0(k:K ring)`)) MP_TAC THENL
       [ALL_TAC; REWRITE_TAC[th]]) THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `g:H` THEN STRIP_TAC THEN
        USE_THEN "gs" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g:H) IN s`)) THEN
        MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) g`; `v:K^2`]
          RING_MATRIX_VECTOR_MUL_2) THEN
        ASM_REWRITE_TAC[RING_VECTOR_2] THEN
        DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
        UNDISCH_TAC
         `ring_sub k
           (ring_mul k ((v:K^2)$1)
             (ring_add k (ring_mul k (((r:H->K^2^2) g)$2$1) (v$1))
                         (ring_mul k ((r g)$2$2) (v$2))))
           (ring_mul k (v$2)
             (ring_add k (ring_mul k ((r g)$1$1) (v$1))
                         (ring_mul k ((r g)$1$2) (v$2)))) = ring_0 k` THEN
        MAP_EVERY (fun t ->
          UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
         [`(v:K^2)$1`; `(v:K^2)$2`; `(c:H->K) g`;
          `((r:H->K^2^2) g)$1$1`; `((r:H->K^2^2) g)$1$2`;
          `((r:H->K^2^2) g)$2$1`; `((r:H->K^2^2) g)$2$2`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MAP_EVERY (fun (i,j) ->
      MP_TAC(ISPECL [`k:K ring`; `s:H->bool`;
        mk_abs(`g:H`, subst [i,`i:num`; j,`j:num`]
          `ring_mul k ((c:H->K) g) (((r:H->K^2^2) g)$i$j)`)] RING_SUM))
     [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`] THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
     [`(v:K^2)$1`; `(v:K^2)$2`] THEN
    MAP_EVERY (fun (i,j,nm) ->
      SPEC_TAC(mk_comb(`ring_sum (k:K ring) (s:H->bool)`,
        mk_abs(`g:H`, subst [i,`i:num`; j,`j:num`]
          `ring_mul k ((c:H->K) g) (((r:H->K^2^2) g)$i$j)`)), nm))
     [`1`,`1`,`s11:K`; `1`,`2`,`s12:K`; `2`,`1`,`s21:K`; `2`,`2`,`s22:K`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  UNDISCH_TAC `ring_vector k (v:K^2)` THEN REWRITE_TAC[RING_VECTOR_2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((v:K^2)$1 = ring_0 k /\ v$2 = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v:K^2 = lambda i. ring_0 k)` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v:K^2)$1 = ring_0 k` THENL
   [SUBGOAL_THEN `ring_mul k ((v:K^2)$2) (v$2) = ring_0 k` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC
       `ring_mat2 (ring_0 k) (ring_1 k) (ring_0 k) (ring_0 (k:K ring))` o
       check (fun th -> is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_sub")) (concl th) &&
         not(can (find_term ((=) `group_carrier(G:H group)`)) (concl th)))) THEN
      REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
      MP_TAC(ISPECL [`k:K ring`;
        `ring_mat2 (ring_0 k) (ring_1 k) (ring_0 k) (ring_0 (k:K ring))`;
        `v:K^2`] RING_MATRIX_VECTOR_MUL_2) THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_VECTOR_2] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
      UNDISCH_TAC `(v:K^2)$2 IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN ASM_SMT_TAC[]];
    SUBGOAL_THEN `ring_mul k ((v:K^2)$1) (v$1) = ring_0 k` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC
       `ring_mat2 (ring_0 k) (ring_0 k) (ring_1 k) (ring_0 (k:K ring))` o
       check (fun th -> is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_sub")) (concl th) &&
         not(can (find_term ((=) `group_carrier(G:H group)`)) (concl th)))) THEN
      REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
      MP_TAC(ISPECL [`k:K ring`;
        `ring_mat2 (ring_0 k) (ring_0 k) (ring_1 k) (ring_0 (k:K ring))`;
        `v:K^2`] RING_MATRIX_VECTOR_MUL_2) THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_VECTOR_2] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
      UNDISCH_TAC `(v:K^2)$1 IN ring_carrier k` THEN
      UNDISCH_TAC `(v:K^2)$2 IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]]]);;

let GENERAL_LINEAR_GROUP_NORMAL_CYCLIC_NO_LINE_2 = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (n:H->bool) g0.
        field k /\
        group_homomorphism(G,general_linear_group k) r /\
        (n normal_subgroup_of G) /\ g0 IN group_carrier G /\
        group_carrier(subgroup_generated G (g0 INSERT n)) = group_carrier G /\
        (?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ring_matrix_trace k (r g0) = ring_add k x y /\
               ring_matrix_det k (r g0) = ring_mul k x y) /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?g. g IN group_carrier G /\
                         ~(ring_matrix_vector_mul k (r g) v IN
                           ring_vector_line k v)) /\
        (!u. (u subgroup_of G) /\
             {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2
             ==> !v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                         ==> ?g. g IN u /\
                                 ~(ring_matrix_vector_mul k (r g) v IN
                                   ring_vector_line k v))
        ==> !v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                    ==> ?g. g IN n /\
                            ~(ring_matrix_vector_mul k (r g) v IN
                              ring_vector_line k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (r:H->K^2^2) g IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (r:H->K^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action G (ring_lines k)
      (\g:H. IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:K ring` (INST_TYPE [`:2`,`:N`]
      GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES)) THEN
    UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (r:H->K^2^2)` THEN
    REWRITE_TAC[group_action; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w:K^2.
      g IN group_carrier G /\ ring_vector k w /\ ~(w = lambda i. ring_0 k)
      ==> (IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g))
                 (ring_vector_line k w) = ring_vector_line k w <=>
           ring_matrix_vector_mul k (r g) w IN ring_vector_line k w)`
  (LABEL_TAC "fix") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) g`; `w:K^2`]
      GENERAL_LINEAR_GROUP_FIXES_LINE) THEN
    ASM_SIMP_TAC[IN_RING_VECTOR_LINE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:K^2. ring_vector k w /\ ~(w = lambda i. ring_0 k)
            ==> ring_vector_line k w IN ring_lines k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `!m w:K^2. m IN n /\ ring_vector k w /\ ~(w = lambda i. ring_0 k)
              ==> ring_matrix_vector_mul k ((r:H->K^2^2) m) w IN
                  ring_vector_line k w` THENL
   [SUBGOAL_THEN `ring_matrix k ((r:H->K^2^2) g0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k ((r:H->K^2^2) g0)`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) g0`; `x:K`]
      RING_MATRIX_2_EIGENVECTOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) g0`]
        RING_MATRIX_TRACE_DET_2) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun t ->
        UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
       [`((r:H->K^2^2) g0)$1$1`; `((r:H->K^2^2) g0)$1$2`;
        `((r:H->K^2^2) g0)$2$1`; `((r:H->K^2^2) g0)$2$2`; `x:K`; `y:K`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      DISCH_THEN(X_CHOOSE_THEN `w0:K^2` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `group_carrier G SUBSET
      group_stabilizer G
        (\g:H. IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g)))
        (ring_vector_line k w0)`
    MP_TAC THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "subgroup_generated")) (concl th))) THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET; SUBSET; group_stabilizer; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th]) THEN
          REWRITE_TAC[IN_RING_VECTOR_LINE] THEN EXISTS_TAC `x:K` THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `m:H` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(m:H) IN group_carrier G` ASSUME_TAC THENL
           [ASM SET_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th])];
        MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
        EXISTS_TAC `ring_lines(k:K ring):(K^2->bool)->bool` THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w0:K^2` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_carrier(G:H group)`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_vector_line")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "subgroup_of")) (concl th)) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "IMAGE")) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `g:H` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `w0:K^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    is_forall(rand(concl th)))) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:H`
    (X_CHOOSE_THEN `w1:K^2` STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `v:K^2` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix k ((r:H->K^2^2) g) /\
            ring_unit k (ring_matrix_det k (r g))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "general_linear_group")) (concl th))) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN n
        ==> IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) m))
                  (ring_vector_line k v) = ring_vector_line k v`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(m:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!g. g IN group_carrier G
        ==> IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g))
                  (ring_vector_line k v) = ring_vector_line k v` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `v:K^2` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_carrier(G:H group)`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_vector_line")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "subgroup_of")) (concl th)) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "IMAGE")) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `g:H` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_carrier(G:H group)`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "IMAGE")) (concl th) &&
      not(can (find_term ((=) `w:K^2`)) (concl th)) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_lines")) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g1:H` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP] o check (fun th ->
      is_neg(concl th) && is_forall(rand(concl th)))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action] o check (fun th ->
    is_comb(concl th) && is_const(fst(strip_comb(concl th))) &&
    fst(dest_const(fst(strip_comb(concl th)))) = "group_action")) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act1")
    (CONJUNCTS_THEN2 (LABEL_TAC "act2") (LABEL_TAC "act3"))) THEN
  SUBGOAL_THEN
   `!g m. g IN group_carrier G /\ m IN n
          ==> IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) m))
                (IMAGE (ring_matrix_vector_mul k (r g))
                       (ring_vector_line k v)) =
              IMAGE (ring_matrix_vector_mul k (r g)) (ring_vector_line k v)`
  (LABEL_TAC "C") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(m:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G g) (group_mul G m g) IN (n:H->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(n:H->bool) normal_subgroup_of G` THEN
      REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
      DISCH_THEN(MP_TAC o SPEC `group_inv G (g:H)` o CONJUNCT2) THEN
      ASM_SIMP_TAC[GROUP_INV; SUBSET; FORALL_IN_IMAGE; group_conjugation;
                   GROUP_INV_INV];
      ALL_TAC] THEN
    ABBREV_TAC `m' = group_mul G (group_inv G g) (group_mul G m (g:H))` THEN
    SUBGOAL_THEN `(m':H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) (group_mul G m g)))
            (ring_vector_line k v)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "act3" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G m g = group_mul G g (m':H)` SUBST1_TAC THENL
     [EXPAND_TAC "m'" THEN MATCH_MP_TAC(GROUP_RULE
       `!G m g:A. m IN group_carrier G /\ g IN group_carrier G
                  ==> group_mul G m g =
                      group_mul G g (group_mul G (group_inv G g)
                                      (group_mul G m g))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "act3" (MP_TAC o SPECL [`g:H`; `m':H`;
      `ring_vector_line k (v:K^2)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_vector k (ring_matrix_vector_mul k ((r:H->K^2^2) g) v) /\
            ~(ring_matrix_vector_mul k (r g) v = lambda i. ring_0 k) /\
            IMAGE (ring_matrix_vector_mul k (r g)) (ring_vector_line k v) =
            ring_vector_line k (ring_matrix_vector_mul k (r g) v)`
  (LABEL_TAC "img") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:H` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_unit")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_NONZERO;
                 RING_VECTOR_LINE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g))
                  (ring_vector_line k v) = ring_vector_line k v \/
            IMAGE (ring_matrix_vector_mul k (r g)) (ring_vector_line k v) =
            IMAGE (ring_matrix_vector_mul k (r g1)) (ring_vector_line k v)`
  (LABEL_TAC "D") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~a /\ ~b ==> F) ==> a \/ b`) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n1:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) n1`; `v:K^2`;
                 `ring_matrix_vector_mul k ((r:H->K^2^2) g1) v`;
                 `ring_matrix_vector_mul k ((r:H->K^2^2) g) v`]
    RING_MATRIX_2_THREE_FIXED_LINES) THEN
    USE_THEN "img" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(g1:H) IN group_carrier G`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(g:H) IN group_carrier G`))) THEN
  SUBGOAL_THEN
   `~(ring_vector_line k v =
      ring_vector_line k (ring_matrix_vector_mul k ((r:H->K^2^2) g1) v)) /\
    ~(ring_vector_line k v =
      ring_vector_line k (ring_matrix_vector_mul k (r g) v)) /\
    ~(ring_vector_line k (ring_matrix_vector_mul k ((r:H->K^2^2) g1) v) =
      ring_vector_line k (ring_matrix_vector_mul k (r g) v))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THENL
     [UNDISCH_TAC `~(IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g1))
                     (ring_vector_line k v) = ring_vector_line k v)`;
      UNDISCH_TAC `~(IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g))
                     (ring_vector_line k v) = ring_vector_line k v)`;
      UNDISCH_TAC `~(IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g))
                     (ring_vector_line k v) =
                   IMAGE (ring_matrix_vector_mul k (r g1))
                     (ring_vector_line k v))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix k ((r:H->K^2^2) n1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      USE_THEN "C" (MP_TAC o SPECL [`g1:H`; `n1:H`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "C" (MP_TAC o SPECL [`g:H`; `n1:H`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th])];
    STRIP_TAC] THEN
    UNDISCH_TAC
   `~(ring_matrix_vector_mul k ((r:H->K^2^2) n1) w1 IN
      ring_vector_line k w1)` THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  EXISTS_TAC `((r:H->K^2^2) n1)$1$1` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k ((r:H->K^2^2) n1)`)) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH] THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) n1`; `w1:K^2`]
    RING_MATRIX_VECTOR_MUL_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  UNDISCH_TAC `ring_vector k (w1:K^2)` THEN REWRITE_TAC[RING_VECTOR_2] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `((r:H->K^2^2) n1)$1$2 = ring_0 k` THEN
  UNDISCH_TAC `((r:H->K^2^2) n1)$2$1 = ring_0 k` THEN
  UNDISCH_TAC `((r:H->K^2^2) n1)$1$1 = (r n1)$2$2` THEN
  MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:K`] `(z:K) IN ring_carrier k`))
   [`((r:H->K^2^2) n1)$1$1`; `((r:H->K^2^2) n1)$1$2`;
    `((r:H->K^2^2) n1)$2$1`; `((r:H->K^2^2) n1)$2$2`;
    `(w1:K^2)$1`; `(w1:K^2)$2`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_vector_line k (v:K^2) =
      IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g1))
            (ring_vector_line k v))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector_line k (v:K^2) IN ring_lines k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_orbit G (ring_lines k)
      (\g:H. IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g)))
      (ring_vector_line k v) =
    {ring_vector_line k v,
     IMAGE (ring_matrix_vector_mul k (r g1)) (ring_vector_line k v)}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `L:K^2->bool` THEN GEN_REWRITE_TAC LAND_CONV [IN] THEN
    REWRITE_TAC[group_orbit] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:H` (CONJUNCTS_THEN2 ASSUME_TAC
          (SUBST_ALL_TAC o SYM))))) THEN
      USE_THEN "D" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [EXISTS_TAC `group_id G:H` THEN REWRITE_TAC[GROUP_ID] THEN
        USE_THEN "act2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        CONJ_TAC THENL [ASM_SIMP_TAC[]; EXISTS_TAC `g1:H`] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_orbit G (ring_lines k)
      (\g:H. IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g)))
      (ring_vector_line k v) HAS_SIZE 2`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[HAS_SIZE; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `ring_lines (k:K ring):(K^2->bool)->bool`;
                 `\g:H. IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g))`;
                 `ring_vector_line k (v:K^2)`] ORBIT_STABILIZER_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `{left_coset G g
       (group_stabilizer G
          (\g:H. IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g)))
          (ring_vector_line k v)) | g | g IN group_carrier G}
    HAS_SIZE 2`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP CARD_HAS_SIZE_CONG th)]) o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "=_c")) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `group_stabilizer G
      (\g:H. IMAGE (ring_matrix_vector_mul k ((r:H->K^2^2) g)))
      (ring_vector_line k v)` o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "HAS_SIZE")) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `ring_lines(k:K ring):(K^2->bool)->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `v:K^2`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:H` STRIP_ASSUME_TAC) THEN
  USE_THEN "fix" (MP_TAC o SPECL [`g:H`; `v:K^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_SEED = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K) (n:H->bool)
    (c:H->((num->K)->num->K)->K) t.
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k = 2) /\
        group_homomorphism(G,general_linear_group k) r /\
        group_homomorphism(G,unit_group k) chi /\
        (n subgroup_of G) /\ (!g. g IN n ==> chi g = ring_1 k) /\
        (!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?g. g IN n /\
                         ~(ring_matrix_vector_mul k (r g) v IN
                           ring_vector_line k v)) /\
        (!g. g IN n
             ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ring_matrix_trace k (r g) = ring_add k x y /\
                       ring_matrix_det k (r g) = ring_mul k x y) /\
        c IN crossed_homomorphisms G
               (dual_module k
                 (trace_zero_module k (free_module k {i:num | i < 2})))
               (hom_module_action G
                  (trace_zero_module k (free_module k {i:num | i < 2}))
                  (hom_module_action G (free_module k {i:num | i < 2})
                     (matrix_action k r) (matrix_action k r))
                  (\g. ring_mul k (chi g))) /\
        t IN n /\ r t = ring_matrix_1 k /\
        ~(c t = group_id(FST(dual_module k
                  (trace_zero_module k (free_module k {i:num | i < 2})))))
        ==> ?s. s IN n /\
                (?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ~(x = y) /\
                       ring_matrix_trace k (r s) = ring_add k x y /\
                       ring_matrix_det k (r s) = ring_mul k x y) /\
                !m. m IN group_carrier(FST(dual_module k
                           (trace_zero_module k
                             (free_module k {i:num | i < 2}))))
                    ==> ~(c s =
                          group_div
                           (FST(dual_module k
                             (trace_zero_module k
                               (free_module k {i:num | i < 2}))))
                           (hom_module_action G
                              (trace_zero_module k
                                (free_module k {i:num | i < 2}))
                              (hom_module_action G
                                 (free_module k {i:num | i < 2})
                                 (matrix_action k r) (matrix_action k r))
                              (\g. ring_mul k (chi g)) s m)
                           m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(k:K ring) divides 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `prime(ring_char(k:K ring))` MP_TAC THENL
     [MP_TAC(ISPEC `k:K ring` INTEGRAL_DOMAIN_CHAR) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_FINITE];
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:H->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`]
    GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `group_module k G (trace_zero_module k (free_module k {i:num | i < 2}))
      (hom_module_action G (free_module k {i | i < 2})
         (matrix_action k r) (matrix_action k (r:H->K^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                 FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "trace_zero_module")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "dual_module")) (concl th)))) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "cmem") (LABEL_TAC "ccoc"))) THEN
  SUBGOAL_THEN `(t:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `subgroup_generated G (n:H->bool)`; `r:H->K^2^2`;
                 `(c:H->((num->K)->num->K)->K) t`]
    REGULAR_COMMUTANT_NOT_IN_KERNEL_2) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               HOM_MODULE_ACTION_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:H` (X_CHOOSE_THEN `x:K` (X_CHOOSE_THEN `y:K`
    (X_CHOOSE_THEN `z:(num->K)->num->K` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hom_module_action G (free_module k {i:num | i < 2})
      (matrix_action k (r:H->K^2^2)) (matrix_action k r) (group_inv G h) z = z`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) &&
        rand(concl th) = `z:(num->K)->num->K` &&
        is_comb(lhand(concl th)))) THEN
    TRANS_TAC EQ_TRANS
     `hom_module_action G (free_module k {i:num | i < 2})
        (matrix_action k (r:H->K^2^2)) (matrix_action k r)
        (group_mul G (group_inv G h) h) z` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_LINV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ff. ff IN group_carrier(FST(dual_module k
            (trace_zero_module k (free_module k {i:num | i < 2}))))
          ==> ff (z:(num->K)->num->K) IN ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `ff:((num->K)->num->K)->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `trace_zero_module (k:K ring)
                      (free_module k {i:num | i < 2})`;
                   `ff:((num->K)->num->K)->K`] IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ff. ff IN group_carrier(FST(dual_module k
            (trace_zero_module k (free_module k {i:num | i < 2}))))
          ==> hom_module_action G
                (trace_zero_module k (free_module k {i:num | i < 2}))
                (hom_module_action G (free_module k {i:num | i < 2})
                   (matrix_action k r) (matrix_action k (r:H->K^2^2)))
                (\g. ring_mul k (chi g)) h ff z = ff z`
  ASSUME_TAC THENL
   [X_GEN_TAC `ff:((num->K)->num->K)->K` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [hom_module_action] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ff. ff IN group_carrier(FST(dual_module k
           (trace_zero_module k (free_module k {i:num | i < 2}))))
         ==> hom_module_action G
               (trace_zero_module k (free_module k {i:num | i < 2}))
               (hom_module_action G (free_module k {i:num | i < 2})
                  (matrix_action k r) (matrix_action k (r:H->K^2^2)))
               (\g. ring_mul k (chi g)) t ff = ff`
  ASSUME_TAC THENL
   [X_GEN_TAC `ff:((num->K)->num->K)->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`; `t:H`;
                   `ring_1 (k:K ring)`; `ff:((num->K)->num->K)->K`]
      DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR) THEN
    ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL_GEN (ASSUME
     `module (k:K ring) (dual_module k
        (trace_zero_module k (free_module k {i:num | i < 2})))`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G /\
        (!ff. ff IN group_carrier(FST(dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2}))))
              ==> hom_module_action G
                    (trace_zero_module k (free_module k {i:num | i < 2}))
                    (hom_module_action G (free_module k {i:num | i < 2})
                       (matrix_action k r) (matrix_action k (r:H->K^2^2)))
                    (\g. ring_mul k (chi g)) s ff z = ff z) /\
        ~((c:H->((num->K)->num->K)->K) s z = ring_0 k)
        ==> !m. m IN group_carrier(FST(dual_module k
                       (trace_zero_module k (free_module k {i:num | i < 2}))))
                ==> ~(c s =
                      group_div
                       (FST(dual_module k
                         (trace_zero_module k
                           (free_module k {i:num | i < 2}))))
                       (hom_module_action G
                          (trace_zero_module k
                            (free_module k {i:num | i < 2}))
                          (hom_module_action G
                             (free_module k {i:num | i < 2})
                             (matrix_action k r) (matrix_action k r))
                          (\g. ring_mul k (chi g)) s m)
                       m)`
  (LABEL_TAC "crit") THENL
   [GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:((num->K)->num->K)->K` THEN
    DISCH_TAC THEN DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `group_mul (FST(dual_module k
          (trace_zero_module k (free_module k {i:num | i < 2}))))
          ((c:H->((num->K)->num->K)->K) s) m =
        hom_module_action G
          (trace_zero_module k (free_module k {i:num | i < 2}))
          (hom_module_action G (free_module k {i:num | i < 2})
             (matrix_action k r) (matrix_action k (r:H->K^2^2)))
          (\g. ring_mul k (chi g)) s m`
      MP_TAC THENL
       [REWRITE_TAC[th] THEN MATCH_MP_TAC(GROUP_RULE
         `!G y z:A. y IN group_carrier G /\ z IN group_carrier G
                    ==> group_mul G (group_div G y z) z = y`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o C AP_THM `z:(num->K)->num->K`) THEN
    ASM_SIMP_TAC[DUAL_MODULE_APPLY] THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~((c:H->((num->K)->num->K)->K) s z = ring_0 k)` THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_add r a b = b ==> a = ring_0 r`) THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (t:H) h IN n /\ group_mul G (t:H) h IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:H->K^2^2) (group_mul G t h) = r h` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(r:H->K^2^2) (group_mul G t h) = ring_matrix_mul k (r t) (r h)`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(G,general_linear_group k) (r:H->K^2^2)` THEN
      REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
      ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(c:H->((num->K)->num->K)->K) h z = ring_0 k` THENL
   [EXISTS_TAC `group_mul G (t:H) h` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:K`; `y:K`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "crit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `ff:((num->K)->num->K)->K` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `hom_module_action G
          (trace_zero_module k (free_module k {i:num | i < 2}))
          (hom_module_action G (free_module k {i:num | i < 2})
             (matrix_action k r) (matrix_action k (r:H->K^2^2)))
          (\g. ring_mul k (chi g)) t
          (hom_module_action G
             (trace_zero_module k (free_module k {i:num | i < 2}))
             (hom_module_action G (free_module k {i:num | i < 2})
                (matrix_action k r) (matrix_action k (r:H->K^2^2)))
             (\g. ring_mul k (chi g)) h ff) z` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `(c:H->((num->K)->num->K)->K) t IN group_carrier(FST(dual_module k
          (trace_zero_module k (free_module k {i:num | i < 2})))) /\
        c h IN group_carrier(FST(dual_module k
          (trace_zero_module k (free_module k {i:num | i < 2}))))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "cmem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ccoc" (MP_TAC o SPECL [`t:H`; `h:H`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[DUAL_MODULE_APPLY] THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; ETA_AX]];
    EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:K`; `y:K`] THEN ASM_REWRITE_TAC[];
      USE_THEN "crit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;
