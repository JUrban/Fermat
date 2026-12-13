(* ========================================================================= *)
(* Lattices in modules of GL2 of a finite field: the transfer of the three   *)
(* hypotheses of the reduction theorem from a module W over a field k to a   *)
(* lattice over a subring.                                                   *)
(*                                                                           *)
(* Continuation of FLT/gl2_torus_rational.ml. iota : b -> k is an            *)
(* injective ring homomorphism, L a b-module with a finite basis bl and an   *)
(* action rhol of G = GL2(f), j : L -> W an injective equivariant b-linear   *)
(* map (W with the scalars restricted along iota) that carries bl to a       *)
(* basis of W.                                                               *)
(*                                                                           *)
(*   - GL2_LATTICE_TRANSFER: if the scalar matrices act trivially on W, they *)
(*     do on L; if W has no nonzero vector fixed by all (1 t; 0 1), neither  *)
(*     has L; and the trace of gm on W is iota of the trace of gm on L (no   *)
(*     hypothesis on W beyond group_module).                                 *)
(*   - GL2_CUSPIDAL_LATTICE_MOD_2, _MOD_3, _MOD_3_TWIST: for an ideal jb of  *)
(*     b that contains 2 (resp. 3) and a matrix gm with trace x on W such    *)
(*     that x + 2 is 0, 2 or 4 (resp. 0 or 3; resp. eps x + 2 is 0 or 3 for  *)
(*     a sign eps), the trace of gm on L plus 2 lies in jb (in the twisted   *)
(*     case: eps times the trace, plus 2). With the three cases of           *)
(*     GL2_CUSPIDAL_RATIONAL_CONGRUENCES this is hypothesis (iv) of          *)
(*     GL2_CUSPIDAL_LATTICE_REDUCTION_MAP (FLT/gl2_projective_line.ml)       *)
(*     for the lattice.                                                      *)
(*   - General lemmas: RING_MONOMORPHISM_ADD_RING_OF_NUM_EQ,                 *)
(*     RING_HOMOMORPHISM_SIGN_MUL.                                           *)
(*                                                                           *)
(* The needs line: FLT/gl2_torus_rational.ml (MODULE_TRACE_LATTICE).         *)
(* The file sets the numeral priority to num and type_invention_error on for *)
(* its text, and restores both at the end.                                   *)
(* ========================================================================= *)

needs "FLT/gl2_torus_rational.ml";;

let gl2_torus_lattices_saved_interface = !the_interface;;
let gl2_torus_lattices_saved_invention = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two lemmas on ring homomorphisms.                                         *)
(* ------------------------------------------------------------------------- *)

let RING_MONOMORPHISM_ADD_RING_OF_NUM_EQ = prove
 (`!(b:P ring) (k:A ring) (iota:P->A) t m n.
        ring_monomorphism (b,k) iota /\ t IN ring_carrier b
        ==> (ring_add k (iota t) (ring_of_num k m) = ring_of_num k n <=>
             ring_add b t (ring_of_num b m) = ring_of_num b n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:P ring`; `k:A ring`; `iota:P->A`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`b:P ring`; `k:A ring`; `iota:P->A`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_OF_NUM];
    DISCH_THEN(MP_TAC o AP_TERM `iota:P->A`) THEN
    ASM_SIMP_TAC[RING_OF_NUM]]);;

let RING_HOMOMORPHISM_SIGN_MUL = prove
 (`!(b:P ring) (k:A ring) (iota:P->A) p t.
        ring_homomorphism (b,k) iota /\ t IN ring_carrier b
        ==> ring_mul k (if p then ring_1 k else ring_neg k (ring_1 k))
                       (iota t) =
            iota (ring_mul b (if p then ring_1 b else ring_neg b (ring_1 b))
                             t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`b:P ring`; `k:A ring`; `iota:P->A`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`b:P ring`; `k:A ring`; `iota:P->A`]
    RING_HOMOMORPHISM_NEG) THEN
  MP_TAC(ISPECL [`b:P ring`; `k:A ring`; `iota:P->A`]
    RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_1; RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The transfer from W to a lattice.                                         *)
(* ------------------------------------------------------------------------- *)

let GL2_LATTICE_TRANSFER = prove
 (`!(k:A ring) (f:B ring) (W:C group#(A->C->C)) act (b:P ring)
    (iota:P->A) (L:Q group#(P->Q->Q)) rhol (j:Q->C) bl.
        ring_monomorphism (b,k) iota /\
        group_module k (general_linear_group f) W act /\
        group_module b (general_linear_group f) L rhol /\
        FINITE bl /\ module_basis b L bl /\
        group_module_homomorphism b (general_linear_group f)
          (L,restrict_scalars iota W) (rhol,act) j /\
        (!x y. x IN group_carrier(FST L) /\ y IN group_carrier(FST L) /\
               j x = j y
               ==> x = y) /\
        module_basis k W (IMAGE j bl)
        ==> ((!c x. ring_unit f c /\ x IN group_carrier(FST W)
                    ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x)
             ==> (!c x. ring_unit f c /\ x IN group_carrier(FST L)
                        ==> rhol (ring_mat2 c (ring_0 f) (ring_0 f) c) x =
                            x)) /\
            ((!x. x IN group_carrier(FST W) /\
                  (!t. t IN ring_carrier f
                       ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))
                               x = x)
                  ==> x = group_id(FST W))
             ==> (!x. x IN group_carrier(FST L) /\
                      (!t. t IN ring_carrier f
                           ==> rhol (ring_mat2 (ring_1 f) t (ring_0 f)
                                               (ring_1 f)) x = x)
                      ==> x = group_id(FST L))) /\
            (!gm. gm IN group_carrier(general_linear_group f)
                  ==> module_trace b L (rhol gm) IN ring_carrier b /\
                      module_trace k W (act gm) =
                      iota (module_trace b L (rhol gm)))`,
  let gt = `general_linear_group (f:B ring):(B^2^2)group` in
  let gin t = mk_comb(mk_comb(`(IN):B^2^2->(B^2^2->bool)->bool`,t),
                      mk_comb(`group_carrier:(B^2^2)group->B^2^2->bool`,gt))
  in
  REWRITE_TAC[FORALL_PAIR_THM; restrict_scalars; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:B ring`; `wg:C group`; `ws:A->C->C`;
    `act:B^2^2->C->C`; `b:P ring`; `iota:P->A`; `lg:Q group`;
    `ls:P->Q->Q`; `rhol:B^2^2->Q->Q`; `j:Q->C`; `bl:Q->bool`] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["mono";"gmw";"gml";"finbl";"basl";"gmh";"inj";"basw"]
    (CONJUNCTS th))) THEN
  USE_THEN "mono" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[ring_monomorphism]) THEN
  USE_THEN "gmw" (LABEL_TAC "whom" o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[group_module]) THEN
  USE_THEN "gmw" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[group_module]) THEN
  USE_THEN "gml" (LABEL_TAC "lhom" o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[group_module]) THEN
  USE_THEN "gmh" (MP_TAC o REWRITE_RULE[group_module_homomorphism; FST]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jlin") (LABEL_TAC "jeq")) THEN
  USE_THEN "jlin" (MP_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "jcar" (CONJUNCT1(CONJUNCT1 th)) THEN
    LABEL_TAC "j0" (CONJUNCT1(CONJUNCT2(CONJUNCT1 th)))) THEN
  USE_THEN "gml" (MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[FST; SND] THEN gl2tm_action_tac THEN
  SUBGOAL_THEN `(bl:Q->bool) SUBSET group_carrier lg` ASSUME_TAC THENL
   [USE_THEN "basl" (fun th -> MESON_TAC[th; MODULE_BASIS_SUBSET]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "centre") THEN
    MAP_EVERY X_GEN_TAC [`c:B`; `x:Q`] THEN STRIP_TAC THEN
    SUBGOAL_THEN (gin `ring_mat2 c (ring_0 f) (ring_0 f) (c:B):B^2^2`)
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
      ALL_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "jeq" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "jcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "nofix") THEN
    X_GEN_TAC `x:Q` THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GROUP_ID];
      USE_THEN "j0" SUBST1_TAC THEN
      USE_THEN "nofix" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "jcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      USE_THEN "jeq" (MP_TAC o SPECL
       [`ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 (f:B ring)):B^2^2`;
        `x:Q`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN bl /\ y IN bl /\ (j:Q->C) x = j y ==> x = y) /\
    CARD(IMAGE (j:Q->C) bl) = CARD bl /\ FINITE(IMAGE j bl)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(bl:Q->bool) SUBSET group_carrier lg` THEN
      REWRITE_TAC[SUBSET] THEN USE_THEN "inj" (fun th -> MESON_TAC[th]);
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `bl:Q->bool` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "lhom" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`b:P ring`; `k:A ring`; `iota:P->A`; `(lg:Q group,ls:P->Q->Q)`;
      `(wg:C group,ws:A->C->C)`; `j:Q->C`; `bl:Q->bool`;
      `(rhol:B^2^2->Q->Q) gm`; `(act:B^2^2->C->C) gm`]
     MODULE_TRACE_LATTICE) THEN
    REWRITE_TAC[restrict_scalars; FST; SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "lhom" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "whom" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:Q` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "jeq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The congruences for a lattice: t is the trace on the lattice, iota t the  *)
(* trace on W, jb an ideal of b that contains 2 or 3.                        *)
(* ------------------------------------------------------------------------- *)

let GL2_CUSPIDAL_LATTICE_MOD_2 = prove
 (`!(k:A ring) (b:P ring) (iota:P->A) jb t.
        ring_monomorphism (b,k) iota /\ ring_ideal b jb /\
        ring_of_num b 2 IN jb /\ t IN ring_carrier b /\
        (ring_add k (iota t) (ring_of_num k 2) = ring_of_num k 0 \/
         ring_add k (iota t) (ring_of_num k 2) = ring_of_num k 2 \/
         ring_add k (iota t) (ring_of_num k 2) = ring_of_num k 4)
        ==> ring_add b t (ring_of_num b 2) IN jb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_ADD_RING_OF_NUM_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_OF_NUM_0; ARITH_RULE `4 = 2 * 2`; RING_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_0; IN_RING_IDEAL_LMUL; RING_OF_NUM]);;

let GL2_CUSPIDAL_LATTICE_MOD_3 = prove
 (`!(k:A ring) (b:P ring) (iota:P->A) jb t.
        ring_monomorphism (b,k) iota /\ ring_ideal b jb /\
        ring_of_num b 3 IN jb /\ t IN ring_carrier b /\
        (ring_add k (iota t) (ring_of_num k 2) = ring_of_num k 0 \/
         ring_add k (iota t) (ring_of_num k 2) = ring_of_num k 3)
        ==> ring_add b t (ring_of_num b 2) IN jb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_ADD_RING_OF_NUM_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_OF_NUM_0] THEN ASM_SIMP_TAC[IN_RING_IDEAL_0]);;

let GL2_CUSPIDAL_LATTICE_MOD_3_TWIST = prove
 (`!(k:A ring) (b:P ring) (iota:P->A) jb t p.
        ring_monomorphism (b,k) iota /\ ring_ideal b jb /\
        ring_of_num b 3 IN jb /\ t IN ring_carrier b /\
        (ring_add k
          (ring_mul k (if p then ring_1 k else ring_neg k (ring_1 k))
                      (iota t))
          (ring_of_num k 2) = ring_of_num k 0 \/
         ring_add k
          (ring_mul k (if p then ring_1 k else ring_neg k (ring_1 k))
                      (iota t))
          (ring_of_num k 2) = ring_of_num k 3)
        ==> ring_add b
             (ring_mul b (if p then ring_1 b else ring_neg b (ring_1 b)) t)
             (ring_of_num b 2) IN jb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN `ring_homomorphism (b,k) (iota:P->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SIGN_MUL] THEN DISCH_TAC THEN
  MATCH_MP_TAC GL2_CUSPIDAL_LATTICE_MOD_3 THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `iota:P->A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  SIMP_TAC[RING_1; RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := gl2_torus_lattices_saved_interface;;
type_invention_error := gl2_torus_lattices_saved_invention;;
