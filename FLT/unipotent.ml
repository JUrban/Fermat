(* ========================================================================= *)
(* Deformations unipotent on a subgroup. For a set N of elements of G, such  *)
(* as an inertia group at a place not above p, a lift rho over an Artinian   *)
(* local l-algebra (a,h,p) is unipotent on N when the characteristic         *)
(* polynomial of rho(g) is (X - 1)^n for every g in N (unipotent_condition n *)
(* N). By deformationdet.ml's MODULE_CHARPOLY_PUSHFORWARD this is a          *)
(* deformation condition in the sense of defcondition.ml when N lies in G:   *)
(* it is invariant under strict equivalence (UNIPOTENT_CONDITION_STRICT, by  *)
(* MODULE_CHARPOLY_ISOMORPHISM), stable under pushforward and detected along *)
(* jointly injective pairs, coefficient by coefficient                       *)
(* (UNIPOTENT_CONDITION_PUSHFORWARD, UNIPOTENT_CONDITION_JOINT), and it      *)
(* holds over every copy of k if rb is unipotent on N                        *)
(* (UNIPOTENT_CONDITION_RESIDUE_FIELD). A lift whose kernel contains N is    *)
(* unipotent on N (UNIPOTENT_CONDITION_KERNEL), so an unramified condition   *)
(* implies this one.                                                         *)
(*                                                                           *)
(* For n = 2 the characteristic polynomial of f is X^2 - tr(f) X + det(f),   *)
(* so f is unipotent iff tr f = 2 and det f = 1                              *)
(* (MODULE_CHARPOLY_UNIPOTENT_2). If rb is unipotent on N, the tangent       *)
(* cocycles of the condition are the crossed homomorphisms c with tr c(g) =  *)
(* 0 and tr(c(g) rb(g)) = 0 for g in N (UNIPOTENT_CONDITION_COCYCLES), and   *)
(* the tangent space consists of the classes of their tangent lifts          *)
(* (UNIPOTENT_CONDITION_TANGENT). For general n the first-order condition    *)
(* involves every coefficient of the characteristic polynomial; FLT needs    *)
(* only n = 2.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

needs "FLT/deformationdet.ml";;

(* ------------------------------------------------------------------------- *)
(* Rank 2. For a 2 x 2 matrix the characteristic polynomial is monic of      *)
(* degree 2, with coefficient of X minus the trace and constant coefficient  *)
(* the determinant (RING_CHARPOLY_DEG_COEFF, RING_CHARPOLY_COEFF_TRACE,      *)
(* RING_CHARPOLY_COEFF_0), so two such matrices have the same characteristic *)
(* polynomial iff they have the same trace and determinant                   *)
(* (RING_CHARPOLY_EQ_CARD_2). Comparing with the identity (RING_CHARPOLY_ID, *)
(* RING_DET_I), an endomorphism of a free module of rank 2 over a nontrivial *)
(* ring has characteristic polynomial (X - 1)^2 iff its trace is 2 and its   *)
(* determinant is 1 (MODULE_CHARPOLY_UNIPOTENT_2).                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_CHARPOLY_UNIPOTENT_2 = prove
 (`!(r:A ring) f.
        ~(ring_1 r = ring_0 r) /\
        module_homomorphism r
          (free_module r {i:num | i < 2},free_module r {i | i < 2}) f
        ==> (module_charpoly r (free_module r {i | i < 2}) f =
             poly_pow r (poly_sub r (poly_var r one)
                                    (poly_const r (ring_1 r))) 2 <=>
             module_trace r (free_module r {i | i < 2}) f = ring_of_num r 2 /\
             module_det r (free_module r {i | i < 2}) f = ring_1 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_CHARPOLY_FREE_MODULE; FREE_MODULE_TRACE;
               MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < 2}`] RING_CHARPOLY_ID) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_CHARPOLY_EQ_CARD_2 o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {i:num | i < 2}`;
                     `free_module (r:A ring) {i:num | i < 2}`;
                     `f:(num->A)->num->A`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC
        `free_module_basis (r:A ring) {i:num | i < 2} i`) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[RING_DET_I; FINITE_NUMSEG_LT; RING_SUM_CONST; RING_1;
           CARD_NUMSEG_LT; RING_MUL_RID; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent condition. unipotent_condition n N (a,h,p) rho holds when   *)
(* rho(g) has characteristic polynomial (X - 1)^n for every g in N. For N    *)
(* inside G it is invariant under strict equivalence                         *)
(* (UNIPOTENT_CONDITION_STRICT) and stable under pushforward                 *)
(* (UNIPOTENT_CONDITION_PUSHFORWARD: the characteristic polynomial of the    *)
(* pushforward along f is f o charpoly, and f o (X - 1)^n = (X - 1)^n by     *)
(* POLY_COMPOSE_HOMOMORPHISM_X_MINUS_POW). It is detected along a jointly    *)
(* injective pair (UNIPOTENT_CONDITION_JOINT), since two polynomials agree   *)
(* when each coefficient does. If rb is unipotent on N it holds over every   *)
(* copy of k (UNIPOTENT_CONDITION_RESIDUE_FIELD, by                          *)
(* DEFORMATION_LIFT_MODULE_CHARPOLY). If every member of a kernel family     *)
(* contains N, a lift whose kernel is in the family is unipotent on N, since *)
(* rho(g) is then the identity (UNIPOTENT_CONDITION_KERNEL, by               *)
(* MODULE_CHARPOLY_FREE_MODULE_ID).                                          *)
(* ------------------------------------------------------------------------- *)

let unipotent_condition = new_definition
 `unipotent_condition n (N:H->bool) (a:A ring,h:L->A,p:A->K)
                      (rho:H->(num->A)->num->A) <=>
        !g. g IN N
            ==> module_charpoly a (free_module a {i:num | i < n}) (rho g) =
                poly_pow a (poly_sub a (poly_var a one)
                                       (poly_const a (ring_1 a))) n`;;

let UNIPOTENT_CONDITION_STRICT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) N.
        N SUBSET group_carrier G
        ==> lift_condition_strict G n k rb (l,pl)
              (unipotent_condition n N:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_strict; unipotent_condition;
              strictly_equivalent_lifts; deformation_lift; group_module;
              SUBSET] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM((fun th ->
    REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(g:H) IN N`))]) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_charpoly")) (concl th))) THEN
  MATCH_MP_TAC MODULE_CHARPOLY_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`f:(num->A)->num->A`;
    `IMAGE (free_module_basis (a:A ring) {i:num | i < n}) {i | i < n}`] THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
               MODULE_BASIS_FREE_MODULE]);;

let UNIPOTENT_CONDITION_PUSHFORWARD = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) N.
        N SUBSET group_carrier G
        ==> lift_condition_pushforward G n k rb (l,pl)
              (unipotent_condition n N:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
              (unipotent_condition n N:
                 B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool)`,
  REWRITE_TAC[lift_condition_pushforward; unipotent_condition;
              pushforward_lift; deformation_lift; group_module; SUBSET] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`;
                 `(rho:H->(num->A)->num->A) g`]
    MODULE_CHARPOLY_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_NONTRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`l:L ring`; `k:K ring`; `pl:L->K`; `h':L->B`;
                          `p':B->K`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `ring_1 a:A`; `n:num`]
    POLY_COMPOSE_HOMOMORPHISM_X_MINUS_POW) THEN
  ASM_SIMP_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1]);;

let UNIPOTENT_CONDITION_JOINT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) N.
        N SUBSET group_carrier G
        ==> lift_condition_joint G n k rb (l,pl)
              (unipotent_condition n N:
                 D ring#(L->D)#(D->K)->(H->(num->D)->num->D)->bool)
              (unipotent_condition n N:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
              (unipotent_condition n N:
                 B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool)`,
  REWRITE_TAC[lift_condition_joint; unipotent_condition; pushforward_lift;
              deformation_lift; group_module; SUBSET] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:H` THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL ([`l:L ring`; `k:K ring`; `pl:L->K`] @ t)
                 ARTINIAN_LOCAL_ALGEBRA_NONTRIVIAL) THEN
               ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [[`d:D ring`; `hd:L->D`; `pd:D->K`]; [`a:A ring`; `ha:L->A`; `pa:A->K`];
    [`b:B ring`; `hb:L->B`; `pb:B->K`]] THEN
  SUBGOAL_THEN
   `(f:D->A)(ring_1 d) = ring_1 a /\ (g:D->B)(ring_1 d) = ring_1 b`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism d
      (free_module d {i:num | i < n},free_module d {i | i < n})
      ((rho:H->(num->D)->num->D) x)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:D->A) o module_charpoly d (free_module d {i:num | i < n})
                 ((rho:H->(num->D)->num->D) x) =
    f o poly_pow d (poly_sub d (poly_var d one) (poly_const d (ring_1 d))) n /\
    (g:D->B) o module_charpoly d (free_module d {i:num | i < n}) (rho x) =
    g o poly_pow d (poly_sub d (poly_var d one) (poly_const d (ring_1 d))) n`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`n:num`; `d:D ring`; `a:A ring`; `f:D->A`;
                     `(rho:H->(num->D)->num->D) x`]
        MODULE_CHARPOLY_PUSHFORWARD) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`d:D ring`; `a:A ring`; `f:D->A`; `ring_1 d:D`; `n:num`]
        POLY_COMPOSE_HOMOMORPHISM_X_MINUS_POW) THEN
      ASM_SIMP_TAC[RING_1];
      MP_TAC(ISPECL [`n:num`; `d:D ring`; `b:B ring`; `g:D->B`;
                     `(rho:H->(num->D)->num->D) x`]
        MODULE_CHARPOLY_PUSHFORWARD) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`d:D ring`; `b:B ring`; `g:D->B`; `ring_1 d:D`; `n:num`]
        POLY_COMPOSE_HOMOMORPHISM_X_MINUS_POW) THEN
      ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_charpoly d (free_module d {i:num | i < n})
      ((rho:H->(num->D)->num->D) x) IN ring_carrier(poly_ring d (:1)) /\
    poly_pow d (poly_sub d (poly_var d one) (poly_const d (ring_1 d))) n IN
    ring_carrier(poly_ring d (:1))`
  MP_TAC THENL
   [ASM_SIMP_TAC[MODULE_CHARPOLY_FREE_MODULE; FINITE_NUMSEG_LT;
                 RING_CHARPOLY] THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_POW;
             RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
             RING_1];
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial;
                ring_powerseries] THEN
    STRIP_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN STRIP_TAC THEN
  X_GEN_TAC `m:1->num` THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let vs,bod = strip_forall(concl th) in
    length vs = 2 && is_imp bod && is_eq(rand bod))) THEN
  ASM_REWRITE_TAC[]);;

let UNIPOTENT_CONDITION_RESIDUE_FIELD = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) N.
        group_module k G (free_module k {i:num | i < n}) rb /\
        N SUBSET group_carrier G /\
        (!g. g IN N
             ==> module_charpoly k (free_module k {i | i < n}) (rb g) =
                 poly_pow k (poly_sub k (poly_var k one)
                                        (poly_const k (ring_1 k))) n)
        ==> lift_condition_residue_field G n k rb (l,pl)
              (unipotent_condition n N:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_residue_field; unipotent_condition; SUBSET] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ARTINIAN_LOCAL_ALGEBRA_NONTRIVIAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [artinian_local_algebra]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    MATCH_MP RESIDUE_MAP_FIELD o check (fun th ->
      concl th = `residue_map (l:L ring,k:K ring) pl`)) THEN
  SUBGOAL_THEN `(p:A->K)(ring_1 a) = ring_1 k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism a
      (free_module a {i:num | i < n},free_module a {i | i < n})
      ((rho:H->(num->A)->num->A) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[deformation_lift; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A->K) o module_charpoly a (free_module a {i:num | i < n})
                 ((rho:H->(num->A)->num->A) g) =
    p o poly_pow a (poly_sub a (poly_var a one) (poly_const a (ring_1 a))) n`
  MP_TAC THENL
   [MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `a:A ring`; `p:A->K`;
                   `rho:H->(num->A)->num->A`; `g:H`]
      DEFORMATION_LIFT_MODULE_CHARPOLY) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`; `ring_1 a:A`; `n:num`]
      POLY_COMPOSE_HOMOMORPHISM_X_MINUS_POW) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_charpoly a (free_module a {i:num | i < n})
      ((rho:H->(num->A)->num->A) g) IN ring_carrier(poly_ring a (:1)) /\
    poly_pow a (poly_sub a (poly_var a one) (poly_const a (ring_1 a))) n IN
    ring_carrier(poly_ring a (:1))`
  MP_TAC THENL
   [ASM_SIMP_TAC[MODULE_CHARPOLY_FREE_MODULE; FINITE_NUMSEG_LT;
                 RING_CHARPOLY] THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_POW;
             RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
             RING_1];
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial;
                ring_powerseries] THEN
    STRIP_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `m:1->num` THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let vs,bod = strip_forall(concl th) in
    length vs = 2 && is_imp bod && is_eq(rand bod))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tangent space for n = 2. Over k[eps] the tangent lift of c at g has   *)
(* trace (tr rb(g),tr(c(g) rb(g))) (MODULE_TRACE_TANGENT_LIFT) and           *)
(* determinant (det rb(g),det rb(g) tr c(g)) (MODULE_DET_TANGENT_LIFT), and  *)
(* 2 and 1 in k[eps] are (2,0) and (1,0). So if rb is unipotent on N, a      *)
(* crossed homomorphism c satisfies the condition at first order iff both tr *)
(* c(g) and tr(c(g) rb(g)) vanish for every g in N                           *)
(* (UNIPOTENT_CONDITION_COCYCLES). By DEFORMATION_CONDITION_TANGENT the      *)
(* tangent space of the deformations unipotent on N consists of the classes  *)
(* of the tangent lifts of these crossed homomorphisms                       *)
(* (UNIPOTENT_CONDITION_TANGENT).                                            *)
(* ------------------------------------------------------------------------- *)

let UNIPOTENT_CONDITION_COCYCLES = prove
 (`!(G:H group) (k:K ring) rb (pl:L->K) N.
        field k /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        N SUBSET group_carrier G /\
        (!g. g IN N
             ==> module_charpoly k (free_module k {i | i < 2}) (rb g) =
                 poly_pow k (poly_sub k (poly_var k one)
                                        (poly_const k (ring_1 k))) 2)
        ==> condition_cocycles G 2 k rb pl (unipotent_condition 2 N) =
            {c | c IN crossed_homomorphisms G
                        (hom_module k (free_module k {i | i < 2},
                                       free_module k {i | i < 2}))
                        (hom_module_action G (free_module k {i | i < 2})
                           rb rb) /\
                 !g. g IN N
                     ==> module_trace k (free_module k {i | i < 2}) (c g) =
                         ring_0 k /\
                         module_trace k (free_module k {i | i < 2})
                           (c g o rb g) =
                         ring_0 k}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[condition_cocycles; unipotent_condition; EXTENSION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `c:H->(num->K)->num->K` THEN
  ASM_CASES_TAC
   `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
      (hom_module k (free_module k {i:num | i < 2},
                     free_module k {i | i < 2}))
      (hom_module_action G (free_module k {i | i < 2}) rb rb)` THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(g:H) IN N` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      ((rb:H->(num->K)->num->K) g) /\
    module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      ((c:H->(num->K)->num->K) g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    UNDISCH_TAC
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module k {i:num | i < 2},
                       free_module k {i | i < 2}))
        (hom_module_action G (free_module k {i | i < 2}) rb rb)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[HOM_MODULE_GEN; MODULE_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(rb:H->(num->K)->num->K) g`]
    MODULE_CHARPOLY_UNIPOTENT_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`dual_numbers_ring (k:K ring)`;
                 `tangent_lift 2 (k:K ring) (rb:H->(num->K)->num->K) c g`]
    MODULE_CHARPOLY_UNIPOTENT_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ] THEN
    REWRITE_TAC[TANGENT_LIFT_DUAL_MAP] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_MAP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (k:K ring) {i:num | i < 2}` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `2:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `c:H->(num->K)->num->K`; `g:H`]
    MODULE_TRACE_TANGENT_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `2:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `c:H->(num->K)->num->K`; `g:H`]
    MODULE_DET_TANGENT_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(SPEC `2:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    (ISPEC `k:K ring` RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION)))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `(c:H->(num->K)->num->K) g`;
                 `IMAGE (free_module_basis (k:K ring) {i:num | i < 2})
                        {i | i < 2}`] MODULE_TRACE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
               MODULE_BASIS_FREE_MODULE] THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_RING; PAIR_EQ; RING_MUL_LID] THEN
  DISCH_THEN(K ALL_TAC) THEN CONV_TAC TAUT);;
