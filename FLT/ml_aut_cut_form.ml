(* ========================================================================= *)
(* THE CUT OF A MODULE WITH A SKEW-SYMMETRIC PERFECT FORM BY AN ENDOMORPHISM *)
(* AND ITS ADJOINT. General algebra; nothing in this file speaks of modular  *)
(* forms.                                                                    *)
(*                                                                           *)
(* The setting: a ring r, an r-module (G,e), and a form bf : G -> G -> r     *)
(* that is linear in each argument, left nondegenerate (bf x y = 0 for all y *)
(* only for x = 0) and left representing (every linear functional on G is    *)
(* bf x for some x of G): the clauses of a perfect pairing as the R = T      *)
(* theorems of modularity lifting ask them. Where it is said, bf is          *)
(* skew-symmetric: bf y x = - bf x y.                                        *)
(*                                                                           *)
(*   MLCF_ADJOINT_EXISTS    every endomorphism f of G has an adjoint g, an   *)
(*                          endomorphism with bf (g x) y = bf x (f y);       *)
(*   MLCF_ADJOINT_UNIQUE    it is unique on G;                               *)
(*   MLCF_SKEW_ADJOINT_SWAP for a skew-symmetric form the adjoint is         *)
(*                          two-sided: bf (f x) y = bf x (g y);              *)
(*   MLCF_ADJOINT_COMMUTES  the adjoint of f commutes with every operator a  *)
(*                          that is self-adjoint and commutes with f;        *)
(*   MLCF_GRAM_SELF_ADJOINT for a two-sided adjoint g of f the composite     *)
(*                          s = g o f is an endomorphism with                *)
(*                          bf (s x) y = bf (f x) (f y) = bf x (s y);        *)
(*   MLCF_SELF_ADJOINT_CUT  over a noetherian ring that is complete for a    *)
(*                          maximal ideal, G finitely generated: for a       *)
(*                          self-adjoint endomorphism s the Fitting          *)
(*                          decomposition G = A + B of FLT/ml_aut_cut_       *)
(*                          alg.ml (A the stable image of s, on which s is   *)
(*                          bijective; B the part on which s is              *)
(*                          topologically nilpotent) is orthogonal on both   *)
(*                          sides, A and B are submodules, the projection    *)
(*                          onto A is self-adjoint, and bf is a perfect      *)
(*                          pairing on A (left nondegenerate; every linear   *)
(*                          functional on the submodule A is bf a for an a   *)
(*                          of A);                                           *)
(*   MLCF_RUNG_ADJOINTS     two modules with skew-symmetric nondegenerate    *)
(*                          forms, maps im : G -> G' and jm : G' -> G with   *)
(*                          bf (jm y) x = bf' y (im x), endomorphisms f, f'  *)
(*                          with adjoints g, g', a scalar u with             *)
(*                          f' o im = u im o f and jm o f' = u f o jm: then  *)
(*                          bf' (im x) y = bf x (jm y), the adjoints satisfy *)
(*                          g' o im = u im o g and jm o g' = u g o jm, and   *)
(*                          the composites s = g o f, s' = g' o f' satisfy   *)
(*                          s' o im = u^2 im o s and jm o s' = u^2 s o jm;   *)
(*   MLCF_RUNG_CUT          hence, when u is a unit, im and jm respect the   *)
(*                          Fitting decompositions of s and s': im maps A    *)
(*                          into A' and B into B', jm maps A' into A and B'  *)
(*                          into B, and both commute with the projections;   *)
(*   MLCF_FORM_ADJOINT      the adjoint as a function: module_form_adjoint   *)
(*                          G bf f x is the element of G that represents     *)
(*                          the functional y |-> bf x (f y);                 *)
(*   MLCF_TRANSPORT_MAP     module_transport_map G e f, the transport of an  *)
(*                          endomorphism f along an isomorphism e of G onto  *)
(*                          another module, is an endomorphism of G with     *)
(*                          e (X x) = f (e x); MLCF_TRANSPORT_COMMUTES: it   *)
(*                          commutes with what e carries to an operator      *)
(*                          commuting with f;                                *)
(*   MLCF_CUT_STABLE        the two parts of the Fitting decomposition of s  *)
(*                          are stable under every endomorphism that         *)
(*                          commutes with s.                                 *)
(*                                                                           *)
(* The first section holds two general lemmas on linear functionals. Two new *)
(* constants, in the last section: module_form_adjoint and                   *)
(* module_transport_map. The file                                            *)
(* pins the numeral priorities after its needs line and restores the         *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let ml_aut_cut_form_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The Fitting decomposition: MLCUT_FITTING, MLCUT_PARTS_INTERTWINE,
   MLCUT_INTERTWINE, MLCUT_TWO_SIDED_ORTHOGONAL, MLCUT_TWO_SIDED *)
needs "FLT/ml_aut_cut_alg.ml";;
type_invention_error := true;;

let ml_aut_cut_form_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. Linear functionals in elementary terms; the elementary         *)
(* clauses of a form that is linear in each argument.                        *)
(* ========================================================================= *)

let MLCF_FUNCTIONAL = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (h:B->A).
        module_homomorphism r ((G,e),ring_module r) h <=>
        (!x. x IN group_carrier G ==> h x IN ring_carrier r) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) = ring_add r (h x) (h y)) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> h(e a x) = ring_mul r a (h x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; ring_module; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
              GSYM CONJ_ASSOC]);;

let MLCF_FORM_BILINEAR = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A).
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y))
        ==> (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> bf x y IN ring_carrier r) /\
            (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                     z IN group_carrier G
                     ==> bf x (group_mul G y z) =
                         ring_add r (bf x y) (bf x z)) /\
            (!a x y. a IN ring_carrier r /\ x IN group_carrier G /\
                     y IN group_carrier G
                     ==> bf x (e a y) = ring_mul r a (bf x y)) /\
            (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                     z IN group_carrier G
                     ==> bf (group_mul G x y) z =
                         ring_add r (bf x z) (bf y z)) /\
            (!a x y. a IN ring_carrier r /\ x IN group_carrier G /\
                     y IN group_carrier G
                     ==> bf (e a x) y = ring_mul r a (bf x y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLCF_FUNCTIONAL] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A tactic for the proofs below: simplification with the assumptions that   *)
(* carry the given labels, the assumptions without a label (memberships) and *)
(* the given theorems, and with nothing else.                                *)
(* ------------------------------------------------------------------------- *)

let MLCF_SIMP_TAC (labs:string list) (ths:thm list) : tactic =
  fun (asl,w) ->
    let named = map (fun l -> assoc l asl) labs
    and plain = map snd (filter (fun (l,_) -> l = "") asl) in
    SIMP_TAC (named @ plain @ ths) (asl,w);;

(* ========================================================================= *)
(* Section 2. Adjoints for a perfect form.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Left nondegeneracy in the form of an equation: two elements with the same *)
(* functional are equal.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLCF_NONDEGENERATE_EQ = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A).
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> bf x y = ring_0 r)
             ==> x = group_id G)
        ==> !x x'. x IN group_carrier G /\ x' IN group_carrier G /\
                   (!y. y IN group_carrier G ==> bf x y = bf x' y)
                   ==> x = x'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l2")
   (CONJUNCTS_THEN2 (LABEL_TAC "l1") (LABEL_TAC "nd"))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`]
    MLCF_FORM_BILINEAR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "l2" ACCEPT_TAC; USE_THEN "l1" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "a1")
     (K ALL_TAC))))) THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `x':B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "eq"))) THEN
  SUBGOAL_THEN `group_div G (x:B) x' IN group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_div G (x:B) x' = group_id G` MP_TAC THENL
   [USE_THEN "nd" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(bf:B->B->A) (group_div G x x') y`; `(bf:B->B->A) x' y`]
     RING_ADD_EQ_RIGHT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "v" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "a1" (MP_TAC o SPECL
     [`group_div G (x:B) x'`; `x':B`; `y:B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `group_mul G (group_div G (x:B) x') x' = x` SUBST1_TAC THENL
     [MATCH_MP_TAC MLCUT_GROUP_DIV_MUL THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "eq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MP_TAC(ISPECL [`G:B group`; `x:B`; `x':B`] GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of an endomorphism: g x represents the functional             *)
(* y |-> bf x (f y); it is linear by nondegeneracy.                          *)
(* ------------------------------------------------------------------------- *)

let MLCF_ADJOINT_EXISTS = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A) (f:B->B).
        module r (G,e) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> bf x y = ring_0 r)
             ==> x = group_id G) /\
        (!h. module_homomorphism r ((G,e),ring_module r) h
             ==> ?x. x IN group_carrier G /\
                     !y. y IN group_carrier G ==> bf x y = h y) /\
        module_homomorphism r ((G,e),(G,e)) f
        ==> ?g. module_homomorphism r ((G,e),(G,e)) g /\
                !x y. x IN group_carrier G /\ y IN group_carrier G
                      ==> bf (g x) y = bf x (f y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "md")
   (CONJUNCTS_THEN2 (LABEL_TAC "l2") (CONJUNCTS_THEN2 (LABEL_TAC "l1")
    (CONJUNCTS_THEN2 (LABEL_TAC "nd") (CONJUNCTS_THEN2 (LABEL_TAC "rp")
      (LABEL_TAC "fh")))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`]
    MLCF_FORM_BILINEAR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "l2" ACCEPT_TAC; USE_THEN "l1" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "a1")
     (LABEL_TAC "m1"))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`]
    MLCF_NONDEGENERATE_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "l2" ACCEPT_TAC; USE_THEN "l1" ACCEPT_TAC;
      USE_THEN "nd" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "nd2")] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MLCUT_ENDO_FACTS) THEN
  ANTS_TAC THENL
   [USE_THEN "fh" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "fc" o CONJUNCT1)] THEN
  USE_THEN "md" (LABEL_TAC "sm" o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN
   `!x. ?z. x IN group_carrier G
            ==> z IN group_carrier G /\
                !y. y IN group_carrier G
                    ==> (bf:B->B->A) z y = bf x ((f:B->B) y)`
  MP_TAC THENL
   [X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN group_carrier G` THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    USE_THEN "rp" (MP_TAC o SPEC `\y:B. (bf:B->B->A) x ((f:B->B) y)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
        `ring_module(r:A ring)`; `f:B->B`; `(bf:B->B->A) x`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      CONJ_TAC THENL
       [USE_THEN "fh" ACCEPT_TAC;
        USE_THEN "l2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:B` THEN DISCH_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` (LABEL_TAC "g")) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (g:B->B) x IN group_carrier G) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (bf:B->B->A) (g x) y = bf x ((f:B->B) y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "gc") (LABEL_TAC "ga")) THENL
   [USE_THEN "g" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  EXISTS_TAC `g:B->B` THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "ga" ACCEPT_TAC] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gc" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `x':B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (x:B) x' IN group_carrier G /\
      (g:B->B) x IN group_carrier G /\ g x' IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "nd2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MLCF_SIMP_TAC ["ga"; "a1"; "fc"] []];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:A->B->B) a x IN group_carrier G /\
      (g:B->B) x IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "sm" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "nd2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sm" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MLCF_SIMP_TAC ["ga"; "m1"; "fc"] []]]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint is unique on G.                                               *)
(* ------------------------------------------------------------------------- *)

let MLCF_ADJOINT_UNIQUE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A) (f:B->B) g g'.
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> bf x y = ring_0 r)
             ==> x = group_id G) /\
        (!x. x IN group_carrier G ==> g x IN group_carrier G) /\
        (!x. x IN group_carrier G ==> g' x IN group_carrier G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (g x) y = bf x (f y)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (g' x) y = bf x (f y))
        ==> !x. x IN group_carrier G ==> g x = g' x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l2")
   (CONJUNCTS_THEN2 (LABEL_TAC "l1") (CONJUNCTS_THEN2 (LABEL_TAC "nd")
    (CONJUNCTS_THEN2 (LABEL_TAC "gc") (CONJUNCTS_THEN2 (LABEL_TAC "gc'")
     (CONJUNCTS_THEN2 (LABEL_TAC "ga") (LABEL_TAC "ga'"))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`]
    MLCF_NONDEGENERATE_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "l2" ACCEPT_TAC; USE_THEN "l1" ACCEPT_TAC;
      USE_THEN "nd" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "nd2")] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "nd2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "gc'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN MLCF_SIMP_TAC ["ga"; "ga'"] []]);;

(* ------------------------------------------------------------------------- *)
(* For a skew-symmetric form an adjoint on one side is an adjoint on the     *)
(* other side: bf (f x) y = - bf y (f x) = - bf (g y) x = bf x (g y).        *)
(* ------------------------------------------------------------------------- *)

let MLCF_SKEW_ADJOINT_SWAP = prove
 (`!(r:A ring) (G:B group) (bf:B->B->A) (f:B->B) (g:B->B).
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf x y IN ring_carrier r) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf y x = ring_neg r (bf x y)) /\
        (!x. x IN group_carrier G ==> f x IN group_carrier G) /\
        (!x. x IN group_carrier G ==> g x IN group_carrier G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (g x) y = bf x (f y))
        ==> !x y. x IN group_carrier G /\ y IN group_carrier G
                  ==> bf (f x) y = bf x (g y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v")
   (CONJUNCTS_THEN2 (LABEL_TAC "sk") (CONJUNCTS_THEN2 (LABEL_TAC "fc")
    (CONJUNCTS_THEN2 (LABEL_TAC "gc") (LABEL_TAC "ga"))))) THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:B->B) x IN group_carrier G /\ (g:B->B) y IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "fc" MATCH_MP_TAC; USE_THEN "gc" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "sk" (MP_TAC o SPECL [`y:B`; `(f:B->B) x`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ga" (MP_TAC o SPECL [`y:B`; `x:B`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "sk" (MP_TAC o SPECL [`x:B`; `(g:B->B) y`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_NEG_NEG THEN USE_THEN "v" MATCH_MP_TAC THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The adjoint g of f commutes with every operator a that is self-adjoint    *)
(* and commutes with f: bf (g (a x)) y = bf (a x) (f y) = bf x (a (f y)) =   *)
(* bf x (f (a y)) = bf (g x) (a y) = bf (a (g x)) y.                         *)
(* ------------------------------------------------------------------------- *)

let MLCF_ADJOINT_COMMUTES = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A) (f:B->B) g (a:B->B).
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> bf x y = ring_0 r)
             ==> x = group_id G) /\
        (!x. x IN group_carrier G ==> f x IN group_carrier G) /\
        (!x. x IN group_carrier G ==> g x IN group_carrier G) /\
        (!x. x IN group_carrier G ==> a x IN group_carrier G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (g x) y = bf x (f y)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (a x) y = bf x (a y)) /\
        (!x. x IN group_carrier G ==> a (f x) = f (a x))
        ==> !x. x IN group_carrier G ==> g (a x) = a (g x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l2")
   (CONJUNCTS_THEN2 (LABEL_TAC "l1") (CONJUNCTS_THEN2 (LABEL_TAC "nd")
    (CONJUNCTS_THEN2 (LABEL_TAC "fc") (CONJUNCTS_THEN2 (LABEL_TAC "gc")
     (CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2 (LABEL_TAC "ga")
      (CONJUNCTS_THEN2 (LABEL_TAC "aa") (LABEL_TAC "af"))))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`]
    MLCF_NONDEGENERATE_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "l2" ACCEPT_TAC; USE_THEN "l1" ACCEPT_TAC;
      USE_THEN "nd" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "nd2")] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:B->B) x IN group_carrier G /\ (g:B->B) x IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ac" MATCH_MP_TAC; USE_THEN "gc" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "nd2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ac" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MLCF_SIMP_TAC ["ga"; "aa"; "af"; "fc"; "ac"] []]);;

(* ------------------------------------------------------------------------- *)
(* For a two-sided adjoint g of f the composite s = g o f is an endomorphism *)
(* with bf (s x) y = bf (f x) (f y) = bf x (s y).                            *)
(* ------------------------------------------------------------------------- *)

let MLCF_GRAM_SELF_ADJOINT = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A) (f:B->B) (g:B->B).
        module_homomorphism r ((G,e),(G,e)) f /\
        module_homomorphism r ((G,e),(G,e)) g /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (g x) y = bf x (f y)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (f x) y = bf x (g y))
        ==> module_homomorphism r ((G,e),(G,e)) (\x. g (f x)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> bf (g (f x)) y = bf (f x) (f y)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> bf (g (f x)) y = bf x (g (f y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh")
   (CONJUNCTS_THEN2 (LABEL_TAC "gh")
    (CONJUNCTS_THEN2 (LABEL_TAC "ga") (LABEL_TAC "fa")))) THEN
  USE_THEN "fh" (LABEL_TAC "fc" o CONJUNCT1 o MATCH_MP MLCUT_ENDO_FACTS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
      `(G:B group,e:A->B->B)`; `f:B->B`; `g:B->B`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    CONJ_TAC THENL [USE_THEN "fh" ACCEPT_TAC; USE_THEN "gh" ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THENL
   [MLCF_SIMP_TAC ["ga"; "fc"] [];
    MLCF_SIMP_TAC ["ga"; "fa"; "fc"] []]);;

(* ========================================================================= *)
(* Section 3. The cut by a self-adjoint endomorphism.                        *)
(* ========================================================================= *)

(* A conjunction of assumptions, up to alpha-equivalence.                    *)

let MLCF_HYPS_TAC : tactic =
  fun (asl,w) ->
    let rec pc tm =
      try snd(find (fun (_,th) -> aconv (concl th) tm) asl)
      with Failure _ ->
        if is_conj tm then (let l,r = dest_conj tm in CONJ (pc l) (pc r))
        else failwith "MLCF_HYPS_TAC" in
    ACCEPT_TAC (pc w) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The two parts of a projection are submodules: if c is an endomorphism     *)
(* with values in s, the identity on s and zero on t, and x - c x lies in t, *)
(* then s is the image and t the kernel of c.                                *)
(* ------------------------------------------------------------------------- *)

let MLCF_PROJECTION_PARTS = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (c:B->B) s t.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) c /\
        s SUBSET group_carrier G /\ t SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> c x IN s /\ group_div G x (c x) IN t) /\
        (!x. x IN s ==> c x = x) /\
        (!x. x IN t ==> c x = group_id G)
        ==> submodule r (G,e) s /\ submodule r (G,e) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ss") (CONJUNCTS_THEN2 (LABEL_TAC "ts")
    (CONJUNCTS_THEN2 (LABEL_TAC "F2") (CONJUNCTS_THEN2 (LABEL_TAC "F3")
      (LABEL_TAC "F4"))))))) THEN
  SUBGOAL_THEN
   `s = group_image (G:B group,G) (c:B->B) /\ t = group_kernel (G,G) c`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `x:B` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "F3" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ss" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(X_CHOOSE_THEN `y:B`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "F2" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "ts" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "F4" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      STRIP_TAC THEN
      USE_THEN "F2" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) then SUBST1_TAC th
                            else NO_TAC) THEN
      REWRITE_TAC[group_div; GROUP_INV_ID] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
        `c:B->B`] SUBMODULE_GROUP_IMAGE);
      MATCH_MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
        `c:B->B`] SUBMODULE_GROUP_KERNEL)] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE CUT BY A SELF-ADJOINT ENDOMORPHISM. Over a noetherian ring complete   *)
(* for a maximal ideal mo, for a finitely generated module G with a perfect  *)
(* form bf and an endomorphism s with bf (s x) y = bf x (s y): the stable    *)
(* image A of s and its topologically nilpotent part B are submodules, the   *)
(* projection onto A along B is a self-adjoint endomorphism, A and B are     *)
(* orthogonal on both sides, and bf is a perfect pairing on A.               *)
(* ------------------------------------------------------------------------- *)

let MLCF_SELF_ADJOINT_CUT =
  let c = `module_fitting_projection r (G:B group,e:A->B->B) mo (s:B->B)`
  and sa = `module_stable_image (G:B group) (s:B->B)`
  and tn = `module_topnil_part r (G:B group,e:A->B->B) mo (s:B->B)` in
  let hc = mk_abs(`x:B`,mk_comb(`h:B->A`,mk_comb(c,`x:B`))) in
  prove
   (`!(r:A ring) mo (G:B group) (e:A->B->B) (bf:B->B->A) (s:B->B).
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> bf x y = ring_0 r)
             ==> x = group_id G) /\
        (!h. module_homomorphism r ((G,e),ring_module r) h
             ==> ?x. x IN group_carrier G /\
                     !y. y IN group_carrier G ==> bf x y = h y) /\
        module_homomorphism r ((G,e),(G,e)) s /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (s x) y = bf x (s y))
        ==> submodule r (G,e) (module_stable_image G s) /\
            submodule r (G,e) (module_topnil_part r (G,e) mo s) /\
            module_homomorphism r ((G,e),(G,e))
              (module_fitting_projection r (G,e) mo s) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> bf (module_fitting_projection r (G,e) mo s x) y =
                       bf x (module_fitting_projection r (G,e) mo s y)) /\
            (!a z. a IN module_stable_image G s /\
                   z IN module_topnil_part r (G,e) mo s
                   ==> bf a z = ring_0 r /\ bf z a = ring_0 r) /\
            (!a. a IN module_stable_image G s /\
                 (!y. y IN module_stable_image G s ==> bf a y = ring_0 r)
                 ==> a = group_id G) /\
            (!h. module_homomorphism r
                   ((subgroup_generated G (module_stable_image G s),e),
                    ring_module r) h
                 ==> ?a. a IN module_stable_image G s /\
                         !y. y IN module_stable_image G s
                             ==> bf a y = h y)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "l2")
       (CONJUNCTS_THEN2 (LABEL_TAC "l1") (CONJUNCTS_THEN2 (LABEL_TAC "nd")
        (CONJUNCTS_THEN2 (LABEL_TAC "rp") (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "sa"))))))))))) THEN
    MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                   `s:B->B`] MLCUT_FITTING) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "F1")
     (CONJUNCTS_THEN2 (LABEL_TAC "F2") (CONJUNCTS_THEN2 (LABEL_TAC "F3")
      (CONJUNCTS_THEN2 (LABEL_TAC "F4") (K ALL_TAC))))) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->B`]
      MODULE_BICOMMUTANT) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "F1" (LABEL_TAC "ch" o CONJUNCT1 o
      CONJUNCT2 o REWRITE_RULE[CONJUNCT1 th; IN_ELIM_THM])) THEN
    SUBGOAL_THEN
     (mk_conj(mk_binop `(SUBSET):(B->bool)->(B->bool)->bool` sa
                `group_carrier (G:B group)`,
              mk_binop `(SUBSET):(B->bool)->(B->bool)->bool` tn
                `group_carrier (G:B group)`))
    (CONJUNCTS_THEN2 (LABEL_TAC "As") (LABEL_TAC "Bs")) THENL
     [REWRITE_TAC[module_stable_image; module_topnil_part; SUBSET;
                  IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; c; sa; tn]
      MLCF_PROJECTION_PARTS) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Asub") (LABEL_TAC "Bsub")) THEN
    MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                   `s:B->B`; `s:B->B`; `bf:B->B->A`]
      MLCUT_TWO_SIDED_ORTHOGONAL) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "O1") (LABEL_TAC "O2")) THEN
    MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                   `s:B->B`; `s:B->B`; `bf:B->B->A`] MLCUT_TWO_SIDED) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "C1")
     (CONJUNCTS_THEN2 (LABEL_TAC "P1") (CONJUNCTS_THEN2 (LABEL_TAC "P2")
       (K ALL_TAC)))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "Asub" ACCEPT_TAC;
      USE_THEN "Bsub" ACCEPT_TAC;
      USE_THEN "ch" ACCEPT_TAC;
      USE_THEN "C1" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`a:B`; `z:B`] THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "O1" MATCH_MP_TAC; USE_THEN "O2" MATCH_MP_TAC] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "P1" MATCH_MP_TAC THEN USE_THEN "nd" ACCEPT_TAC;
      X_GEN_TAC `h:B->A` THEN DISCH_TAC THEN
      USE_THEN "rp" (fun rp ->
        USE_THEN "P2" (fun p2 -> MP_TAC(SPEC hc (MP p2 rp)))) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`r:A ring`; `(G:B group,e:A->B->B)`;
          mk_pair(mk_comb(mk_comb(`subgroup_generated:B group->(B->bool)
                                    ->B group`,`G:B group`),sa),
                  `e:A->B->B`);
          `ring_module(r:A ring)`; c; `h:B->A`]
         MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
        CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        MP_TAC(ISPECL
         [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
          sa; c] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
        REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL [USE_THEN "ch" ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        USE_THEN "F2" (MP_TAC o SPEC `x:B`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN USE_THEN "F3" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 4. The rung: two modules with skew-symmetric forms and maps im,   *)
(* jm between them that are adjoint to each other.                           *)
(* ========================================================================= *)

(* The conjuncts of a theorem as assumptions with the given labels (the      *)
(* empty label: no label).                                                   *)

let MLCF_LABELS (labs:string list) : thm_tactic =
  fun th ->
    MAP_EVERY (fun (l,t) -> if l = "" then ASSUME_TAC t else LABEL_TAC l t)
              (zip labs (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* The adjoints through a rung. bf, bf' skew-symmetric and nondegenerate;    *)
(* g, g' adjoints of f, f'; jm adjoint to im on one side; f' o im =          *)
(* u im o f and jm o f' = u f o jm. Then jm is adjoint to im on the other    *)
(* side as well, g' o im = u im o g, jm o g' = u g o jm, and the composites  *)
(* g o f, g' o f' pass im and jm with the scalar u^2.                        *)
(* ------------------------------------------------------------------------- *)

let MLCF_RUNG_ADJOINTS = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A) (f:B->B) (g:B->B)
    (G':C group) (e':A->C->C) (bf':C->C->A) (f':C->C) (g':C->C)
    (im:B->C) (jm:C->B) u.
        module r (G,e) /\ module r (G',e') /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> bf x y = ring_0 r)
             ==> x = group_id G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf y x = ring_neg r (bf x y)) /\
        (!x. x IN group_carrier G'
             ==> module_homomorphism r ((G',e'),ring_module r) (bf' x)) /\
        (!y. y IN group_carrier G'
             ==> module_homomorphism r ((G',e'),ring_module r)
                   (\x. bf' x y)) /\
        (!x. x IN group_carrier G' /\
             (!y. y IN group_carrier G' ==> bf' x y = ring_0 r)
             ==> x = group_id G') /\
        (!x y. x IN group_carrier G' /\ y IN group_carrier G'
               ==> bf' y x = ring_neg r (bf' x y)) /\
        module_homomorphism r ((G,e),(G,e)) f /\
        module_homomorphism r ((G,e),(G,e)) g /\
        module_homomorphism r ((G',e'),(G',e')) f' /\
        module_homomorphism r ((G',e'),(G',e')) g' /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (g x) y = bf x (f y)) /\
        (!x y. x IN group_carrier G' /\ y IN group_carrier G'
               ==> bf' (g' x) y = bf' x (f' y)) /\
        module_homomorphism r ((G,e),(G',e')) im /\
        module_homomorphism r ((G',e'),(G,e)) jm /\
        (!y x. y IN group_carrier G' /\ x IN group_carrier G
               ==> bf (jm y) x = bf' y (im x)) /\
        u IN ring_carrier r /\
        (!x. x IN group_carrier G ==> f' (im x) = e' u (im (f x))) /\
        (!y. y IN group_carrier G' ==> jm (f' y) = e u (f (jm y)))
        ==> (!x y. x IN group_carrier G /\ y IN group_carrier G'
                   ==> bf' (im x) y = bf x (jm y)) /\
            (!x. x IN group_carrier G ==> g' (im x) = e' u (im (g x))) /\
            (!y. y IN group_carrier G' ==> jm (g' y) = e u (g (jm y))) /\
            (!x. x IN group_carrier G
                 ==> g' (f' (im x)) = e' (ring_mul r u u) (im (g (f x)))) /\
            (!y. y IN group_carrier G'
                 ==> jm (g' (f' y)) = e (ring_mul r u u) (g (f (jm y))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLCF_LABELS
   ["md"; "md'"; "l2"; "l1"; "nd"; "sk"; "l2'"; "l1'"; "nd'"; "sk'";
    "fh"; "gh"; "fh'"; "gh'"; "ga"; "ga'"; "imh"; "jmh"; "adj"; "";
    "r1"; "r2"]) THEN
  MAP_EVERY (fun l -> USE_THEN l (STRIP_ASSUME_TAC o REWRITE_RULE
    [module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]))
   ["fh"; "gh"; "fh'"; "gh'"; "imh"; "jmh"] THEN
  MAP_EVERY (fun l -> USE_THEN l
    (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def])) ["md"; "md'"] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`]
    MLCF_FORM_BILINEAR) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(MLCF_LABELS ["v"; "a2"; "m2"; "a1"; "m1"]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `bf':C->C->A`]
    MLCF_FORM_BILINEAR) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(MLCF_LABELS ["v'"; "a2'"; "m2'"; "a1'"; "m1'"]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`]
    MLCF_NONDEGENERATE_EQ) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN(LABEL_TAC "nd2")] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `bf':C->C->A`]
    MLCF_NONDEGENERATE_EQ) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN(LABEL_TAC "nd2'")] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G'
          ==> (bf':C->C->A) ((im:B->C) x) y = (bf:B->B->A) x ((jm:C->B) y)`
  (LABEL_TAC "c0") THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(im:B->C) x IN group_carrier G' /\ (jm:C->B) y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
    USE_THEN "sk'" (MP_TAC o SPECL [`y:C`; `(im:B->C) x`]) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "adj" (MP_TAC o SPECL [`y:C`; `x:B`]) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "sk" (MP_TAC o SPECL [`x:B`; `(jm:C->B) y`]) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_NEG_NEG THEN USE_THEN "v" MATCH_MP_TAC THEN
    MLCF_HYPS_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (g':C->C) ((im:B->C) x) = (e':A->C->C) u (im ((g:B->B) x))`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(im:B->C) x IN group_carrier G' /\ (g:B->B) x IN group_carrier G /\
      im (g x) IN group_carrier G'`
    STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
    USE_THEN "nd2'" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MLCF_SIMP_TAC [] [];
      MLCF_SIMP_TAC [] [];
      X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(f':C->C) z IN group_carrier G' /\ (jm:C->B) z IN group_carrier G /\
        (f:B->B) (jm z) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
      MLCF_SIMP_TAC ["ga'"; "c0"; "r2"; "m2"; "m1'"; "ga"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G'
        ==> (jm:C->B) ((g':C->C) y) = (e:A->B->B) u ((g:B->B) (jm y))`
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g':C->C) y IN group_carrier G' /\ (jm:C->B) y IN group_carrier G /\
      (g:B->B) (jm y) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
    USE_THEN "nd2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MLCF_SIMP_TAC [] [];
      MLCF_SIMP_TAC [] [];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(im:B->C) z IN group_carrier G' /\ (f:B->B) z IN group_carrier G /\
        im (f z) IN group_carrier G'`
      STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
      MLCF_SIMP_TAC ["adj"; "ga'"; "r1"; "m2'"; "m1"; "ga"] []];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "c0" ACCEPT_TAC;
    USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "c2" ACCEPT_TAC;
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:B->B) x IN group_carrier G /\
      (im:B->C) (f x) IN group_carrier G' /\
      (g:B->B) (f x) IN group_carrier G /\
      im (g (f x)) IN group_carrier G'`
    STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
    MLCF_SIMP_TAC ["r1"; "c1"] [];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f':C->C) y IN group_carrier G' /\
      (jm:C->B) y IN group_carrier G /\
      (f:B->B) (jm y) IN group_carrier G /\
      (g:B->B) (f (jm y)) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
    MLCF_SIMP_TAC ["c2"; "r2"] []]);;

(* ------------------------------------------------------------------------- *)
(* The cut through a rung. If s' o im = w im o s and jm o s' = w s o jm      *)
(* with a unit w, then im and jm respect the Fitting decompositions of s     *)
(* and s' and commute with the two projections (MLCUT_PARTS_INTERTWINE,      *)
(* MLCUT_INTERTWINE; for jm with the inverse of w).                          *)
(* ------------------------------------------------------------------------- *)

let MLCF_RUNG_CUT = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) (s:B->B)
    (G':C group) (e':A->C->C) (s':C->C) (im:B->C) (jm:C->B) w.
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        module r (G',e') /\ finitely_generated_module r (G',e') /\
        module_homomorphism r ((G,e),(G,e)) s /\
        module_homomorphism r ((G',e'),(G',e')) s' /\
        module_homomorphism r ((G,e),(G',e')) im /\
        module_homomorphism r ((G',e'),(G,e)) jm /\
        ring_unit r w /\
        (!x. x IN group_carrier G ==> s' (im x) = e' w (im (s x))) /\
        (!y. y IN group_carrier G' ==> jm (s' y) = e w (s (jm y)))
        ==> (!x. x IN module_stable_image G s
                 ==> im x IN module_stable_image G' s') /\
            (!x. x IN module_topnil_part r (G,e) mo s
                 ==> im x IN module_topnil_part r (G',e') mo s') /\
            (!y. y IN module_stable_image G' s'
                 ==> jm y IN module_stable_image G s) /\
            (!y. y IN module_topnil_part r (G',e') mo s'
                 ==> jm y IN module_topnil_part r (G,e) mo s) /\
            (!x. x IN group_carrier G
                 ==> module_fitting_projection r (G',e') mo s' (im x) =
                     im (module_fitting_projection r (G,e) mo s x)) /\
            (!y. y IN group_carrier G'
                 ==> module_fitting_projection r (G,e) mo s (jm y) =
                     jm (module_fitting_projection r (G',e') mo s' y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLCF_LABELS
   [""; ""; ""; "md"; ""; ""; ""; "sh"; ""; ""; "jmh"; "wu"; ""; "r2"]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "wu" (ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  USE_THEN "wu" (ASSUME_TAC o MATCH_MP RING_UNIT_INV) THEN
  USE_THEN "wu" (LABEL_TAC "winv" o MATCH_MP RING_MUL_LINV) THEN
  SUBGOAL_THEN `ring_inv r (w:A) IN ring_carrier r` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY (fun l -> USE_THEN l (STRIP_ASSUME_TAC o REWRITE_RULE
    [module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]))
   ["sh"; "jmh"] THEN
  USE_THEN "md" (MLCF_LABELS [""; ""; ""; ""; "as"; "one"] o
    GEN_REWRITE_RULE I [module_def]) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G'
        ==> (s:B->B) ((jm:C->B) y) =
            (e:A->B->B) (ring_inv r w) (jm ((s':C->C) y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(jm:C->B) y IN group_carrier G /\ (s:B->B) (jm y) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [MLCF_SIMP_TAC [] []; ALL_TAC] THEN
    USE_THEN "r2" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "as" (MP_TAC o SPECL
     [`ring_inv r (w:A)`; `w:A`; `(s:B->B) ((jm:C->B) y)`]) THEN
    ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "winv" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "one" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `mo:A->bool`; `s:B->B`; `s':C->C`; `im:B->C`; `w:A`]
   MLCUT_PARTS_INTERTWINE) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':C group`; `e':A->C->C`; `G:B group`; `e:A->B->B`;
    `mo:A->bool`; `s':C->C`; `s:B->B`; `jm:C->B`; `ring_inv r (w:A)`]
   MLCUT_PARTS_INTERTWINE) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "j1") (LABEL_TAC "j2")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`; `G':C group`;
    `e':A->C->C`; `s:B->B`; `s':C->C`; `im:B->C`; `w:A`]
   MLCUT_INTERTWINE) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN(LABEL_TAC "i3")] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `mo:A->bool`; `G':C group`; `e':A->C->C`; `G:B group`;
    `e:A->B->B`; `s':C->C`; `s:B->B`; `jm:C->B`; `ring_inv r (w:A)`]
   MLCUT_INTERTWINE) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN(LABEL_TAC "j3")] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "i1" ACCEPT_TAC; USE_THEN "i2" ACCEPT_TAC;
    USE_THEN "j1" ACCEPT_TAC; USE_THEN "j2" ACCEPT_TAC;
    USE_THEN "i3" ACCEPT_TAC; USE_THEN "j3" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 5. The adjoint and the transport of an endomorphism as functions, *)
(* so that the cut of a module is a term in the form and the endomorphism.   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The adjoint of f for the form bf on G: the element that represents the    *)
(* functional y |-> bf x (f y). For a perfect form it is the endomorphism of *)
(* MLCF_ADJOINT_EXISTS.                                                      *)
(* ------------------------------------------------------------------------- *)

let module_form_adjoint = new_definition
 `module_form_adjoint (G:B group) (bf:B->B->A) (f:B->B) =
    \x. @z. z IN group_carrier G /\
            !y. y IN group_carrier G ==> bf z y = bf x (f y)`;;

let MLCF_FORM_ADJOINT = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (bf:B->B->A) (f:B->B).
        module r (G,e) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> bf x y = ring_0 r)
             ==> x = group_id G) /\
        (!h. module_homomorphism r ((G,e),ring_module r) h
             ==> ?x. x IN group_carrier G /\
                     !y. y IN group_carrier G ==> bf x y = h y) /\
        module_homomorphism r ((G,e),(G,e)) f
        ==> module_homomorphism r ((G,e),(G,e)) (module_form_adjoint G bf f) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> bf (module_form_adjoint G bf f x) y = bf x (f y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MLCF_LABELS ["md"; "l2"; "l1"; "nd"; "rp"; "fh"] th) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MLCF_ADJOINT_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B`
    (CONJUNCTS_THEN2 (LABEL_TAC "gh") (LABEL_TAC "ga"))) THEN
  USE_THEN "gh" (LABEL_TAC "gc" o CONJUNCT1 o MATCH_MP MLCUT_ENDO_FACTS) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> module_form_adjoint G (bf:B->B->A) f x IN group_carrier G /\
            (!y. y IN group_carrier G
                 ==> bf (module_form_adjoint G bf f x) y = bf x (f y))`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[module_form_adjoint] THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `(g:B->B) x` THEN CONJ_TAC THENL
     [USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN USE_THEN "ga" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (bf:B->B->A) (module_form_adjoint G bf f x) y = bf x (f y)`
  (LABEL_TAC "sa") THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "sel" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "sa" ACCEPT_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
    `g:B->B`; `module_form_adjoint (G:B group) (bf:B->B->A) (f:B->B)`]
   MODULE_HOMOMORPHISM_EQ) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "md" ACCEPT_TAC; USE_THEN "gh" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `bf:B->B->A`; `f:B->B`;
    `module_form_adjoint (G:B group) (bf:B->B->A) (f:B->B)`; `g:B->B`]
   MLCF_ADJOINT_UNIQUE) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "l2" ACCEPT_TAC; USE_THEN "l1" ACCEPT_TAC;
    USE_THEN "nd" ACCEPT_TAC;
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "sel" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    USE_THEN "gc" ACCEPT_TAC; USE_THEN "sa" ACCEPT_TAC;
    USE_THEN "ga" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transport of an endomorphism f of H along an isomorphism e of G onto  *)
(* H: the endomorphism of G that e carries to f.                             *)
(* ------------------------------------------------------------------------- *)

let module_transport_map = new_definition
 `module_transport_map (G:B group) (e:B->C) (f:C->C) =
    \x. @y. y IN group_carrier G /\ e y = f (e x)`;;

let MLCF_TRANSPORT_MAP = prove
 (`!(r:A ring) (G:B group) (s:A->B->B) (H:C group) (t:A->C->C)
    (e:B->C) (f:C->C).
        module r (G,s) /\ module r (H,t) /\
        module_isomorphism r ((G,s),(H,t)) e /\
        module_homomorphism r ((H,t),(H,t)) f
        ==> module_homomorphism r ((G,s),(G,s))
              (module_transport_map G e f) /\
            (!x. x IN group_carrier G
                 ==> module_transport_map G e f x IN group_carrier G /\
                     e (module_transport_map G e f x) = f (e x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MLCF_LABELS ["md"; "mh"; "iso"; "fh"]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
                 `t:A->C->C`; `e:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gi:C->B` (CONJUNCTS_THEN2 (LABEL_TAC "giso")
    (CONJUNCTS_THEN2 (LABEL_TAC "ge") (LABEL_TAC "eg")))) THEN
  USE_THEN "iso" (LABEL_TAC "eh" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "giso" (LABEL_TAC "gh" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "eh" (LABEL_TAC "ec" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "gh" (LABEL_TAC "gc" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "fh" (LABEL_TAC "fc" o CONJUNCT1 o MATCH_MP MLCUT_ENDO_FACTS) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> module_transport_map G (e:B->C) f x IN group_carrier G /\
            e (module_transport_map G e f x) = (f:C->C) (e x)`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[module_transport_map] THEN
    CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `(gi:C->B) ((f:C->C) ((e:B->C) x))` THEN
    SUBGOAL_THEN `(f:C->C) ((e:B->C) x) IN group_carrier H` ASSUME_TAC THENL
     [USE_THEN "fc" MATCH_MP_TAC THEN USE_THEN "ec" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "gc" MATCH_MP_TAC; USE_THEN "eg" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "sel" ACCEPT_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `G:B group`; `s:A->B->B`; `G:B group`; `s:A->B->B`;
    `\x:B. (gi:C->B) ((f:C->C) ((e:B->C) x))`;
    `module_transport_map (G:B group) (e:B->C) (f:C->C)`]
   MODULE_HOMOMORPHISM_EQ)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "md" ACCEPT_TAC;
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `(G:B group,s:A->B->B)`; `(H:C group,t:A->C->C)`;
      `(G:B group,s:A->B->B)`; `\x:B. (f:C->C) ((e:B->C) x)`; `gi:C->B`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "gh" ACCEPT_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,s:A->B->B)`; `(H:C group,t:A->C->C)`;
      `(H:C group,t:A->C->C)`; `e:B->C`; `f:C->C`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    CONJ_TAC THENL [USE_THEN "eh" ACCEPT_TAC; USE_THEN "fh" ACCEPT_TAC];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "sel" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "ge" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transport of f commutes with an operator a of G that e carries to an  *)
(* operator b of H commuting with f.                                         *)
(* ------------------------------------------------------------------------- *)

let MLCF_TRANSPORT_COMMUTES = prove
 (`!(r:A ring) (G:B group) (s:A->B->B) (H:C group) (t:A->C->C)
    (e:B->C) (f:C->C) (a:B->B) (b:C->C).
        module r (G,s) /\ module r (H,t) /\
        module_isomorphism r ((G,s),(H,t)) e /\
        module_homomorphism r ((H,t),(H,t)) f /\
        (!x. x IN group_carrier G
             ==> a x IN group_carrier G /\ e (a x) = b (e x)) /\
        (!y. y IN group_carrier H ==> f (b y) = b (f y))
        ==> !x. x IN group_carrier G
                ==> module_transport_map G e f (a x) =
                    a (module_transport_map G e f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLCF_LABELS ["md"; "mh"; "iso"; "fh"; "ab"; "fb"]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
                 `t:A->C->C`; `e:B->C`; `f:C->C`] MLCF_TRANSPORT_MAP) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; DISCH_THEN(LABEL_TAC "sel" o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
                 `t:A->C->C`; `e:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ANTS_TAC THENL [MLCF_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gi:C->B`
    (LABEL_TAC "ge" o CONJUNCT1 o CONJUNCT2)) THEN
  USE_THEN "iso" (LABEL_TAC "ec" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "ab" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")) THEN
  USE_THEN "sel" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")) THEN
  USE_THEN "sel" (MP_TAC o SPEC `(a:B->B) x`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e3")) THEN
  USE_THEN "ab" (MP_TAC o SPEC
    `module_transport_map G (e:B->C) (f:C->C) (x:B)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e4")) THEN
  SUBGOAL_THEN
   `(e:B->C) (module_transport_map G e (f:C->C) ((a:B->B) x)) =
    e (a (module_transport_map G e f x))`
  MP_TAC THENL
   [USE_THEN "e3" SUBST1_TAC THEN USE_THEN "e4" SUBST1_TAC THEN
    USE_THEN "e1" SUBST1_TAC THEN USE_THEN "e2" SUBST1_TAC THEN
    USE_THEN "fb" MATCH_MP_TAC THEN USE_THEN "ec" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `gi:C->B`) THEN
  USE_THEN "ge" (MP_TAC o SPEC
    `module_transport_map G (e:B->C) (f:C->C) ((a:B->B) x)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ge" (MP_TAC o SPEC
    `(a:B->B) (module_transport_map G (e:B->C) (f:C->C) x)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two parts of the Fitting decomposition of s are stable under every    *)
(* endomorphism that commutes with s.                                        *)
(* ------------------------------------------------------------------------- *)

let MLCF_CUT_STABLE = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) (s:B->B) (a:B->B).
        maximal_ideal r mo /\ module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) s /\
        module_homomorphism r ((G,e),(G,e)) a /\
        (!x. x IN group_carrier G ==> a (s x) = s (a x))
        ==> (!x. x IN module_stable_image G s
                 ==> a x IN module_stable_image G s) /\
            (!x. x IN module_topnil_part r (G,e) mo s
                 ==> a x IN module_topnil_part r (G,e) mo s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLCF_LABELS [""; "md"; "sh"; "ah"; "com"]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "sh" (LABEL_TAC "sc" o CONJUNCT1 o MATCH_MP MLCUT_ENDO_FACTS) THEN
  USE_THEN "ah" (LABEL_TAC "ac" o CONJUNCT1 o MATCH_MP MLCUT_ENDO_FACTS) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
    `mo:A->bool`; `s:B->B`; `s:B->B`; `a:B->B`; `ring_1 (r:A ring)`]
   MLCUT_PARTS_INTERTWINE) THEN
  REPEAT CONJ_TAC THEN TRY MLCF_HYPS_TAC THENL
   [MATCH_ACCEPT_TAC RING_UNIT_1;
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "com" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "md" (MATCH_MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [module_def]) THEN
    USE_THEN "sc" MATCH_MP_TAC THEN USE_THEN "ac" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_form_saved_interface;;
type_invention_error := ml_aut_cut_form_saved_tie;;
