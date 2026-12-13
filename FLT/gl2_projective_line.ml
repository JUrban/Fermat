(* ========================================================================= *)
(* The modules of GL2(F_q) on the projective line and the reduction of a     *)
(* lattice of rank q - 1 without fixed vector of the unipotent matrices.     *)
(*                                                                           *)
(* For a prime q, the group G = GL2(F_q) acts on the q + 1 points of the     *)
(* projective line P^1(F_q) (cuspidal_projline q, the lines of F_q^2) and so *)
(* on the functions k[P^1] with values in a field k (cuspidal_ind q k). The  *)
(* file studies the submodules of k[P^1]: the functions of sum 0 (the        *)
(* augmentation submodule, "St_0") and the constants, and the quotient of    *)
(* the first by the second when q + 1 = 0 in k (the heart of the permutation *)
(* module, "Vb"). It contains:                                               *)
(*                                                                           *)
(*   - general lemmas, which do not mention GL2: traces are additive on      *)
(*     short exact sequences (MODULE_TRACE_SHORT_EXACT); a criterion for     *)
(*     absolute irreducibility by a norm that lands in a line                *)
(*     (GROUP_MODULE_NORM_LINE_ABSOLUTELY_IRREDUCIBLE); the permutation      *)
(*     module of a finite G-set xs over k (constants permutation_...): the   *)
(*     two short exact sequences k -> functions of sum 0 -> heart and        *)
(*     functions of sum 0 -> all functions -> k, dimensions, the trace of a  *)
(*     group element as the number of its fixed points (one less on the      *)
(*     functions of sum 0, two less on the heart), and the absolute          *)
(*     irreducibility of the functions of sum 0 (when the number of points   *)
(*     is not 0 in k) and of the heart (when it is 0 in k) for groups with   *)
(*     suitable simply transitive sets of elements                           *)
(*     (PERMUTATION_AUGMENTATION_ABSOLUTELY_IRREDUCIBLE,                     *)
(*     PERMUTATION_HEART_ABSOLUTELY_IRREDUCIBLE); a function whose           *)
(*     translates under such a set differ from it by constants is constant   *)
(*     off the fixed point (PERMUTATION_INVARIANT_MODULO_CONSTANTS), so the  *)
(*     heart has no nonzero fixed vector                                     *)
(*     (PERMUTATION_HEART_NO_FIXED_VECTOR), the invariant functions are      *)
(*     those constant off the fixed point and the invariant functions of sum *)
(*     0 are the multiples of one function (PERMUTATION_INVARIANT_FUNCTIONS, *)
(*     PERMUTATION_AUGMENTATION_INVARIANT_LINE), and with an element that    *)
(*     moves the fixed point the functions modulo the constants have no      *)
(*     nonzero fixed element (PERMUTATION_CONSTANTS_QUOTIENT_NO_FIXED); the  *)
(*     direct sum of the constants and the functions of sum 0 when the       *)
(*     number of points is not 0 in k (PERMUTATION_MODULE_DIRECT_SUM) and    *)
(*     the sequence k -> functions -> functions modulo constants             *)
(*     (PERMUTATION_CONSTANTS_SEQUENCE);                                     *)
(*   - the projective line over a field in coordinates, the action of the    *)
(*     matrices (a b; 0 1), and the instances for GL2 of a finite field f    *)
(*     (RING_LINES_AUGMENTATION_ABSOLUTELY_IRREDUCIBLE,                      *)
(*     RING_LINES_HEART_ABSOLUTELY_IRREDUCIBLE_GEN: the heart is absolutely  *)
(*     irreducible already under any subgroup containing the matrices        *)
(*     (a b; 0 1));                                                          *)
(*   - the same for GL2(F_q) in the terms cuspidal_projline, cuspidal_ind:   *)
(*     GL2_PROJLINE_AUGMENTATION_SEQUENCE, GL2_PROJLINE_HEART_SEQUENCE (the  *)
(*     Jordan-Hoelder factors k, heart, k of k[P^1] when the characteristic  *)
(*     of k divides q + 1), the dimensions q and q - 1, and                  *)
(*     GL2_PROJLINE_AUGMENTATION_ABSOLUTELY_IRREDUCIBLE (characteristic not  *)
(*     dividing q + 1), GL2_PROJLINE_HEART_ABSOLUTELY_IRREDUCIBLE            *)
(*     (characteristic dividing q + 1; _AFFINE: already under the matrices   *)
(*     (a b; 0 1)), GL2_PROJLINE_HEART_NO_UNIPOTENT_FIXED (no nonzero vector *)
(*     of the heart is fixed by the matrices (1 t; 0 1)),                    *)
(*     GL2_PROJLINE_DIRECT_SUM (k[P^1] is the direct sum of the constants    *)
(*     and the functions of sum 0 when the characteristic does not divide q  *)
(*     + 1), GL2_PROJLINE_CONSTANTS_SEQUENCE (k -> k[P^1] ->                 *)
(*     k[P^1]/constants), the invariants of the matrices (1 t; 0 1)          *)
(*     (GL2_PROJLINE_UNIPOTENT_INVARIANTS: the functions constant off the    *)
(*     point at infinity; GL2_PROJLINE_AUGMENTATION_UNIPOTENT_INVARIANTS:    *)
(*     among the functions of sum 0 the multiples of the function with the   *)
(*     value q at infinity and -1 elsewhere, which the stabilizer of         *)
(*     infinity fixes) and the invariants of                                 *)
(*     SL2(F_q): the constants in k[P^1] (GL2_PROJLINE_SL2_INVARIANTS), zero *)
(*     in k[P^1]/constants and in the heart                                  *)
(*     (GL2_PROJLINE_QUOTIENT_NO_SL2_FIXED,                                  *)
(*     GL2_PROJLINE_HEART_NO_SL2_FIXED);                                     *)
(*   - the reduction of a lattice (GL2_LATTICE_REDUCTION_HEART for a finite  *)
(*     field, GL2_CUSPIDAL_LATTICE_REDUCTION for F_q): let b be an integral  *)
(*     domain of characteristic 0 with a residue map onto a field k whose    *)
(*     kernel is the set of nonunits, and let G act on the free module       *)
(*     b^(q-1) so that the scalar matrices act trivially, no nonzero vector  *)
(*     is fixed by the matrices (1 t; 0 1), and trace + 2 lies in the kernel *)
(*     for every matrix without eigenvalue in F_q. Then the characteristic   *)
(*     of k divides q + 1 and the reduction of the lattice is isomorphic to  *)
(*     the heart. GL2_CUSPIDAL_LATTICE_REDUCTION_MAP gives this as a         *)
(*     surjective semilinear equivariant map from the lattice onto the heart *)
(*     with kernel the multiples of the maximal ideal, for a local principal *)
(*     ideal domain b (FREE_MODULE_RESIDUE_MAP_COMPOSE is the general        *)
(*     lemma).                                                               *)
(*                                                                           *)
(* How the proofs go. No roots of unity and no classification of             *)
(* representations are used. For a finite set of group elements that fixes a *)
(* point and permutes the others simply transitively (the matrices           *)
(* (1 t; 0 1) and the point at infinity), the sum of the translates of a     *)
(* function of sum 0 is a multiple of one function; for the heart the same   *)
(* with the matrices (c 0; 0 1), which fix two points. A module in which     *)
(* such a norm lands in a line, detects every nonzero vector after a         *)
(* translation, and whose line generates the module, is absolutely           *)
(* irreducible. For the lattice: the sum of the translates of a vector under *)
(* the matrices (1 t; 0 1) is fixed by them, hence 0; so the traces of the   *)
(* matrices (1 t; 0 1) gm, t in F_q, add up to 0 for every gm                *)
(* (GROUP_MODULE_UNIPOTENT_TRACE_SUM). With the conjugations among the       *)
(* matrices (a t; 0 1) this gives their traces q - 1, -1, 0 exactly          *)
(* (GROUP_MODULE_AFFINE_TRACE_NO_UNIPOTENT_FIXED), that is, the number of    *)
(* fixed points minus 2. A matrix with a fixed line is conjugate to a scalar *)
(* multiple of such a matrix (GENERAL_LINEAR_GROUP_2_FIXED_LINE_INDUCT), and *)
(* a matrix without fixed line has no eigenvalue, so the image of the trace  *)
(* in k plus 2 is the number of fixed points on all of G                     *)
(* (GL2_LATTICE_CHARACTER_LINES). Summing this over the matrices (t 1; 1 0), *)
(* which have q - 1 fixed points altogether, gives 2 q = q - 1 in k, so      *)
(* q + 1 = 0 in k (GL2_LATTICE_RESIDUE_CHARACTERISTIC). Then the reduction   *)
(* has the character and the dimension of the heart, which is absolutely     *)
(* irreducible; the character criterion                                      *)
(* (ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_CHARACTER) and the theorem of Brauer *)
(* and Nesbitt for absolutely irreducible modules give the isomorphism.      *)
(*                                                                           *)
(* The needs lines: FLT/dsresidualrep.ml for the theorem of Brauer and       *)
(* Nesbitt in the form for absolutely irreducible modules, which asks for    *)
(* equal characters only (BRAUER_NESBITT_ABSOLUTELY_IRREDUCIBLE);            *)
(* FLT/cohshapiroind.ml for cuspidal_projline and cuspidal_ind;              *)
(* Library/representations.ml for group modules, characters, absolute        *)
(* irreducibility and the reduction of a free module, and through it         *)
(* Library/matrix_groups.ml (the lines of F^2, ring_mat2) and                *)
(* Library/linear_algebra.ml (module_trace). The two files of FLT come       *)
(* first because they do not fix the numeral priorities.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 90 of the 109 theorems of this file are kept. *)

needs "FLT/dsresidualrep.ml";;
needs "FLT/cohshapiroind.ml";;
needs "Library/representations.ml";;

let gl2_projective_line_saved_interface = !the_interface;;
let gl2_projective_line_saved_invention = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas on sums, traces and group modules.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A sum over the union of two disjoint injective images.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_UNION_IMAGES = prove
 (`!(G:A group) (f:K->L) (h:J->L) s t (x:L->A).
        abelian_group G /\ FINITE s /\ FINITE t /\
        (!i i'. i IN s /\ i' IN s /\ f i = f i' ==> i = i') /\
        (!j j'. j IN t /\ j' IN t /\ h j = h j' ==> j = j') /\
        (!i j. i IN s /\ j IN t ==> ~(f i = h j)) /\
        (!i. i IN s ==> x(f i) IN group_carrier G) /\
        (!j. j IN t ==> x(h j) IN group_carrier G)
        ==> group_sum G (IMAGE f s UNION IMAGE h t) x =
            group_mul G (group_sum G s (\i. x(f i)))
                        (group_sum G t (\j. x(h j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `IMAGE (f:K->L) s`; `IMAGE (h:J->L) t`;
                 `x:L->A`] GROUP_SUM_UNION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ASM_MESON_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `f:K->L`; `x:L->A`; `s:K->bool`]
    GROUP_SUM_IMAGE) THEN
  MP_TAC(ISPECL [`G:A group`; `h:J->L`; `x:L->A`; `t:J->bool`]
    GROUP_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[o_DEF]);;

let RING_SUM_UNION_IMAGES = prove
 (`!(r:A ring) (f:K->L) (h:J->L) s t (x:L->A).
        FINITE s /\ FINITE t /\
        (!i i'. i IN s /\ i' IN s /\ f i = f i' ==> i = i') /\
        (!j j'. j IN t /\ j' IN t /\ h j = h j' ==> j = j') /\
        (!i j. i IN s /\ j IN t ==> ~(f i = h j))
        ==> ring_sum r (IMAGE f s UNION IMAGE h t) x =
            ring_add r (ring_sum r s (\i. x(f i)))
                       (ring_sum r t (\j. x(h j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `x:L->A`; `IMAGE (f:K->L) s`;
                 `IMAGE (h:J->L) t`] RING_SUM_UNION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:K->L`; `x:L->A`; `s:K->bool`]
    RING_SUM_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `h:J->L`; `x:L->A`; `t:J->bool`]
    RING_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Traces are additive on short exact sequences of finite-dimensional vector *)
(* spaces: if 0 -> M -u-> N -v-> Q -> 0 is exact and f, h, j are             *)
(* endomorphisms of M, N, Q with h u = u f and j v = v h, then               *)
(* tr h = tr f + tr j. Proof: the images under u of a basis of M and lifts   *)
(* of a basis of Q span N and are as many as its dimension, so they form a   *)
(* basis; the diagonal of the matrix of h in it is that of f followed by     *)
(* that of j.                                                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_SHORT_EXACT = prove
 (`!k (M:B group#(A->B->B)) (N:C group#(A->C->C)) (Q:D group#(A->D->D))
     u v f h j.
        field k /\ module k M /\ module k N /\ module k Q /\
        finitely_generated_module k N /\
        short_exact_module_sequence k (M,N,Q) (u,v) /\
        module_homomorphism k (M,M) f /\
        module_homomorphism k (N,N) h /\
        module_homomorphism k (Q,Q) j /\
        (!x. x IN group_carrier(FST M) ==> h(u x) = u(f x)) /\
        (!x. x IN group_carrier(FST N) ==> j(v x) = v(h x))
        ==> module_trace k N h =
            ring_add k (module_trace k M f) (module_trace k Q j)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`Ma:B group`; `ea:A->B->B`; `Mb:C group`; `eb:A->C->C`;
    `Mc:D group`; `ec:A->D->D`; `u:B->C`; `v:C->D`;
    `f:B->B`; `h:C->C`; `j:D->D`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(Ma:B group) /\ abelian_group(Mb:C group) /\
    abelian_group(Mc:D group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(Ma:B group,ea:A->B->B)`; `(Mb:C group,eb:A->C->C)`;
    `(Mc:D group,ec:A->D->D)`; `u:B->C`; `v:C->D`]
   SHORT_EXACT_MODULE_SEQUENCE_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Ma:B group`; `ea:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ba:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `Mc:D group`; `ec:A->D->D`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bc:D->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `Ma:B group`; `ea:A->B->B`; `ba:B->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  MP_TAC(ISPECL [`k:A ring`; `Mc:D group`; `ec:A->D->D`; `bc:D->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC
   `short_exact_module_sequence k
     ((Ma:B group,ea:A->B->B),(Mb:C group,eb:A->C->C),
      (Mc:D group,ec:A->D->D)) (u,v)` THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EPIMORPHISM_GEN; module_exactness; FST; SND;
              group_image; group_kernel] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (Ma,Mb) (u:B->C) /\
    group_homomorphism (Mb,Mc) (v:C->D) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier Ma
           ==> u((ea:A->B->B) a x) = (eb:A->C->C) a (u x)) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier Mb
           ==> v(eb a x) = (ec:A->D->D) a (v x))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier Ma ==> (u:B->C) x IN group_carrier Mb) /\
    (!x. x IN group_carrier Mb ==> (v:C->D) x IN group_carrier Mc) /\
    (!x. x IN group_carrier Ma ==> (f:B->B) x IN group_carrier Ma) /\
    (!x. x IN group_carrier Mb ==> (h:C->C) x IN group_carrier Mb)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier Ma ==> (v:C->D)((u:B->C) x) = group_id Mc) /\
    (!y. y IN group_carrier Mb /\ v y = group_id Mc
         ==> ?x. x IN group_carrier Ma /\ u x = y) /\
    (!z. z IN group_carrier Mc ==> ?y. y IN group_carrier Mb /\ v y = z)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ku")
    (CONJUNCTS_THEN2 (LABEL_TAC "kex") (LABEL_TAC "sur"))) THENL
   [UNDISCH_TAC
     `IMAGE (u:B->C) (group_carrier Ma) =
      {x | x IN group_carrier Mb /\ (v:C->D) x = group_id Mc}` THEN
    UNDISCH_TAC
     `IMAGE (v:C->D) (group_carrier Mb) = group_carrier Mc` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ba:B->bool) SUBSET group_carrier Ma /\
    (bc:D->bool) SUBSET group_carrier Mc`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_BASIS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:D->C. !z. z IN bc ==> w z IN group_carrier Mb /\ (v:C->D)(w z) = z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y y'. y IN ba /\ y' IN ba /\ (u:B->C) y = u y' ==> y = y') /\
    (!z z'. z IN bc /\ z' IN bc /\ (w:D->C) z = w z' ==> z = z') /\
    (!y z. y IN ba /\ z IN bc ==> ~((u:B->C) y = (w:D->C) z))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`y:B`; `z:D`] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(Mc:D group,ec:A->D->D)`; `bc:D->bool`]
        MODULE_INDEPENDENT_NONZERO) THEN
      ASM_REWRITE_TAC[TRIVIAL_RING_10; FST] THEN
      MATCH_MP_TAC(TAUT `a /\ b ==> ~(a ==> ~b)`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[module_basis]; ALL_TAC] THEN
      SUBGOAL_THEN `group_id Mc:D = z` SUBST1_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (u:B->C) ba UNION IMAGE (w:D->C) bc) /\
    (IMAGE (u:B->C) ba UNION IMAGE (w:D->C) bc) SUBSET group_carrier Mb /\
    CARD(IMAGE (u:B->C) ba UNION IMAGE (w:D->C) bc) <=
    CARD(ba:B->bool) + CARD(bc:D->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[SUBSET];
      TRANS_TAC LE_TRANS
       `CARD(IMAGE (u:B->C) ba) + CARD(IMAGE (w:D->C) bc)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_UNION_LE THEN ASM_SIMP_TAC[FINITE_IMAGE];
        MATCH_MP_TAC LE_ADD2 THEN ASM_SIMP_TAC[CARD_IMAGE_LE]]];
    ALL_TAC] THEN
  ABBREV_TAC `bm = IMAGE (u:B->C) ba UNION IMAGE (w:D->C) bc` THEN
  SUBGOAL_THEN
   `(!y. y IN ba ==> (u:B->C) y IN bm) /\
    (!z. z IN bc ==> (w:D->C) z IN bm)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "bm" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span k (Mb:C group,eb:A->C->C) bm = group_carrier Mb`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    MP_TAC(ISPECL [`k:A ring`; `(Mb:C group,eb:A->C->C)`; `bm:C->bool`]
      SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`;
                   `module_span k (Mb:C group,eb:A->C->C) bm`]
      SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s0")
     (CONJUNCTS_THEN2 (LABEL_TAC "sc") (CONJUNCTS_THEN2 (LABEL_TAC "si")
       (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "ss"))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`; `bm:C->bool`]
      MODULE_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(LABEL_TAC "sb") THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(Mc:D group,ec:A->D->D)`; `bc:D->bool`;
                   `(v:C->D) x`] MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:D->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vx"))) THEN
    ABBREV_TAC
     `xc = group_sum Mb bc (\z. (eb:A->C->C) ((d:D->A) z) ((w:D->C) z))` THEN
    SUBGOAL_THEN `(xc:C) IN module_span k (Mb:C group,eb:A->C->C) bm`
    ASSUME_TAC THENL
     [EXPAND_TAC "xc" THEN
      MP_TAC(ISPECL
       [`\y:C. y IN module_span k (Mb:C group,eb:A->C->C) bm`;
        `Mb:C group`; `bc:D->bool`;
        `\z. (eb:A->C->C) ((d:D->A) z) ((w:D->C) z)`]
       GROUP_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "s0" ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "sm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `z:D` THEN STRIP_TAC THEN
        USE_THEN "ss" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(xc:C) IN group_carrier Mb` ASSUME_TAC THENL
     [USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(v:C->D) xc = v x` ASSUME_TAC THENL
     [EXPAND_TAC "xc" THEN
      MP_TAC(ISPECL
       [`Mb:C group`; `Mc:D group`; `v:C->D`; `bc:D->bool`;
        `\z. (eb:A->C->C) ((d:D->A) z) ((w:D->C) z)`]
       GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT] THEN X_GEN_TAC `z:D` THEN
        DISCH_TAC THEN MODULE_ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "vx" (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "kex" (MP_TAC o SPEC `group_div Mb x (xc:C)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV] THEN
      MP_TAC(ISPECL [`Mb:C group`; `Mc:D group`; `v:C->D`]
        GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:C`; `xc:C`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[GROUP_SUM];
      DISCH_THEN(X_CHOOSE_THEN `xa:B` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(u:B->C) xa IN module_span k (Mb:C group,eb:A->C->C) bm`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(Ma:B group,ea:A->B->B)`; `ba:B->bool`;
                     `xa:B`] MODULE_BASIS_COORDINATES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; REWRITE_TAC[FST; SND]] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:B->A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `Ma:B group`; `ea:A->B->B`; `Mb:C group`;
        `eb:A->C->C`; `u:B->C`; `ba:B->bool`; `c:B->A`]
       MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`\y:C. y IN module_span k (Mb:C group,eb:A->C->C) bm`;
        `Mb:C group`; `ba:B->bool`;
        `\y. (eb:A->C->C) ((c:B->A) y) ((u:B->C) y)`]
       GROUP_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "s0" ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "sm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `y:B` THEN STRIP_TAC THEN
        USE_THEN "ss" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x:C = group_mul Mb (u(xa:B)) xc` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_basis k (Mb:C group,eb:A->C->C) bm` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`; `bm:C->bool`]
      MODULE_SPANNING_CONTAINS_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(b:C->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `b:C->bool = bm` (fun th -> ASM_REWRITE_TAC[SYM th]) THEN
    MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`; `b:C->bool`]
      MODULE_DIMENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:B. y IN ba ==> y IN group_carrier Ma) /\
    (!z:D. z IN bc ==> z IN group_carrier Mc) /\
    (!y:C. y IN bm ==> y IN group_carrier Mb)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`; `h:C->C`;
                 `bm:C->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `am:C->C->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "amc") (LABEL_TAC "amh"))) THEN
  SUBGOAL_THEN
   `!y. y IN bm
        ==> (h:C->C) y =
            group_mul Mb
             (group_sum Mb ba
               (\i. (eb:A->C->C) ((am:C->C->A) y ((u:B->C) i)) (u i)))
             (group_sum Mb bc (\i. eb (am y ((w:D->C) i)) (w i)))`
  (LABEL_TAC "fu") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "amh" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`Mb:C group`; `u:B->C`; `w:D->C`; `ba:B->bool`; `bc:D->bool`;
      `\z:C. (eb:A->C->C) ((am:C->C->A) y z) z`]
     GROUP_SUM_UNION_IMAGES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [X_GEN_TAC `i:B`; X_GEN_TAC `i:D`] THEN
    DISCH_TAC THEN MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN bm
        ==> (v:C->D) ((h:C->C) y) =
            group_sum Mc bc
             (\i. (ec:A->D->D) ((am:C->C->A) y ((w:D->C) i)) i)`
  (LABEL_TAC "fv") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "amh" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `Mb:C group`; `eb:A->C->C`; `Mc:D group`; `ec:A->D->D`;
      `v:C->D`; `bm:C->bool`; `(am:C->C->A) y`]
     MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`Mc:D group`; `u:B->C`; `w:D->C`; `ba:B->bool`; `bc:D->bool`;
      `\z:C. (ec:A->D->D) ((am:C->C->A) y z) ((v:C->D) z)`]
     GROUP_SUM_UNION_IMAGES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [X_GEN_TAC `i:B`; X_GEN_TAC `i:D`] THEN
      DISCH_TAC THEN MODULE_ASM_SIMP_TAC[GROUP_ID];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul Mc (group_id Mc)
        (group_sum Mc bc
          (\i. (ec:A->D->D) ((am:C->C->A) y ((w:D->C) i)) i))` THEN
    CONJ_TAC THENL
     [BINOP_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `i:B` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[];
        MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:D` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
      MATCH_MP_TAC GROUP_MUL_LID THEN REWRITE_TAC[GROUP_SUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(Mb:C group,eb:A->C->C)`; `h:C->C`;
                 `bm:C->bool`; `am:C->C->A`] MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:B->C`; `w:D->C`; `ba:B->bool`; `bc:D->bool`;
                 `\y:C. (am:C->C->A) y y`] RING_SUM_UNION_IMAGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THEN CONV_TAC SYM_CONV THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `(Ma:B group,ea:A->B->B)`; `f:B->B`; `ba:B->bool`;
      `\y y'. (am:C->C->A) ((u:B->C) y) (u y')`] MODULE_TRACE_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "amc" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. i IN bc ==> (am:C->C->A) ((u:B->C) y) ((w:D->C) i) = ring_0 k`
    ASSUME_TAC THENL
     [UNDISCH_TAC `module_basis k (Mc:D group,ec:A->D->D) bc` THEN
      REWRITE_TAC[module_basis; module_independent] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`bc:D->bool`; `\i:D. (am:C->C->A) ((u:B->C) y) ((w:D->C) i)`] o
       CONJUNCT2 o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "amc" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "fv" (MP_TAC o SPEC `(u:B->C) y`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(SPEC `y:B` (ASSUME
       `!x. x IN group_carrier Ma
            ==> (h:C->C)((u:B->C) x) = u((f:B->B) x)`)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ku" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME
     `!x y. x IN group_carrier Ma /\ y IN group_carrier Ma /\
            (u:B->C) x = u y
            ==> x = y`) THEN
    ASM_SIMP_TAC[GROUP_SUM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `Ma:B group`; `ea:A->B->B`; `Mb:C group`; `eb:A->C->C`;
      `u:B->C`; `ba:B->bool`; `\z:B. (am:C->C->A) ((u:B->C) y) (u z)`]
     MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `y:B` (ASSUME
     `!x. x IN group_carrier Ma
          ==> (h:C->C)((u:B->C) x) = u((f:B->B) x)`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "fu" (MP_TAC o SPEC `(u:B->C) y`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul Mb
       (group_sum Mb ba
         (\i. (eb:A->C->C) ((am:C->C->A) ((u:B->C) y) (u i)) (u i)))
       (group_id Mb)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
      X_GEN_TAC `i:D` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MODULE_ASM_SIMP_TAC[];
      MATCH_MP_TAC GROUP_MUL_RID THEN REWRITE_TAC[GROUP_SUM]];
    MP_TAC(ISPECL
     [`k:A ring`; `(Mc:D group,ec:A->D->D)`; `j:D->D`; `bc:D->bool`;
      `\z z'. (am:C->C->A) ((w:D->C) z) (w z')`] MODULE_TRACE_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "amc" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:D` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(v:C->D) ((h:C->C) ((w:D->C) z))` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `(w:D->C) z` (ASSUME
       `!x. x IN group_carrier Mb
            ==> (j:D->D)((v:C->D) x) = v((h:C->C) x)`)) THEN
      SUBGOAL_THEN
       `(w:D->C) z IN group_carrier Mb /\ (v:C->D)(w z) = z`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[];
      USE_THEN "fv" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the translates of a vector under a finite subgroup is fixed by *)
(* the subgroup; so it is zero in a module without fixed vectors.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_SUBGROUP_SUM_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) u x s.
        group_module r G M act /\ u subgroup_of G /\ FINITE u /\
        x IN group_carrier(FST M) /\ s IN u
        ==> act s (group_sum (FST M) u (\t. act t x)) =
            group_sum (FST M) u (\t. act t x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!t:K. t IN u ==> t IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:B group#(A->B->B)),FST M) ((act:K->B->B) s)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_module r G (M:B group#(A->B->B)) (act:K->B->B)` THEN
    REWRITE_TAC[group_module; MODULE_HOMOMORPHISM_GEN] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
    `(act:K->B->B) s`; `u:K->bool`; `\t:K. (act:K->B->B) t x`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (u:K->bool)`; `FST(M:B group#(A->B->B))`;
    `\t:K. (act:K->B->B) t x`; `s:K`] GROUP_SUM_TRANSLATE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

let GROUP_MODULE_SUBGROUP_SUM_EQ_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) u x.
        group_module r G M act /\ u subgroup_of G /\ FINITE u /\
        (!y. y IN group_carrier(FST M) /\ (!s. s IN u ==> act s y = y)
             ==> y = group_id(FST M)) /\
        x IN group_carrier(FST M)
        ==> group_sum (FST M) u (\t. act t x) = group_id(FST M)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GROUP_SUM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_SUBGROUP_SUM_FIXED THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a G-submodule under a G-homomorphism.                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUBMODULE_PREIMAGE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f t.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        group_submodule r G N act' t
        ==> group_submodule r G M act
              {x | x IN group_carrier(FST M) /\ f x IN t}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_submodule; group_module_homomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`; `f:B->C`;
      `t:C->bool`] SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[group_module];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A criterion for absolute irreducibility. Let p be a G-homomorphism of M   *)
(* onto N and s a finite set of group elements such that the "norm" x |->    *)
(* sum over gm in s of gm x, followed by p, lands in the line of p v: it is  *)
(* lam x times p v. If every x with p x <> 0 has a translate with lam <> 0,  *)
(* and M is the only G-submodule that contains v and the kernel of p, then N *)
(* is absolutely irreducible: a nonzero submodule contains p v, hence        *)
(* everything, and a G-endomorphism commutes with the norm, so it multiplies *)
(* p v by a scalar, hence everything.                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_NORM_LINE_ABSOLUTELY_IRREDUCIBLE = prove
 (`!k G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B)
    (act':K->C->C) (p:B->C) (s:K->bool) (lam:B->A) (v:B).
        field k /\ group_module k G M act /\ group_module k G N act' /\
        finitely_generated_module k N /\ ~trivial_group(FST N) /\
        group_module_homomorphism k G (M,N) (act,act') p /\
        IMAGE p (group_carrier(FST M)) = group_carrier(FST N) /\
        FINITE s /\ s SUBSET group_carrier G /\ v IN group_carrier(FST M) /\
        (!x. x IN group_carrier(FST M) ==> lam x IN ring_carrier k) /\
        (!x. x IN group_carrier(FST M)
             ==> p(group_sum (FST M) s (\gm. act gm x)) =
                 SND N (lam x) (p v)) /\
        (!x. x IN group_carrier(FST M) /\ ~(p x = group_id(FST N))
             ==> ?gm. gm IN group_carrier G /\
                      ~(lam(act gm x) = ring_0 k)) /\
        (!w. group_submodule k G M act w /\ v IN w /\
             (!x. x IN group_carrier(FST M) /\ p x = group_id(FST N)
                  ==> x IN w)
             ==> w = group_carrier(FST M))
        ==> absolutely_irreducible_group_module k G N act'`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`Ma:B group`; `ea:A->B->B`; `Mb:C group`; `eb:A->C->C`;
    `act:K->B->B`; `act':K->C->C`; `p:B->C`; `s:K->bool`; `lam:B->A`;
    `v:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "onto") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lamc") (CONJUNCTS_THEN2 (LABEL_TAC "norm")
   (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "gen")))))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(Ma:B group,ea:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(Mb:C group,eb:A->C->C)`;
                 `act':K->C->C`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(Ma:B group) /\ abelian_group(Mb:C group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  SUBGOAL_THEN `!gm:K. gm IN s ==> gm IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier Ma ==> (p:B->C) x IN group_carrier Mb`
  ASSUME_TAC THENL
   [USE_THEN "onto" (SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier Mb
        ==> ?x. x IN group_carrier Ma /\ (p:B->C) x = y`
  (LABEL_TAC "sur") THENL
   [USE_THEN "onto" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier Ma
        ==> group_sum Mb s (\gm. (act':K->C->C) gm ((p:B->C) x)) =
            (eb:A->C->C) ((lam:B->A) x) (p(v:B))`
  (LABEL_TAC "nn") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "norm" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`Ma:B group`; `Mb:C group`; `p:B->C`; `s:K->bool`;
      `\gm:K. (act:K->B->B) gm x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `gm:K` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `Mb:C group`; `eb:A->C->C`;
                 `act':K->C->C`] ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[irreducible_group_module] THEN ASM_REWRITE_TAC[FST] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `ys:C->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `ys = {group_id(Mb:C group)}` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
      GEN_REWRITE_RULE I [group_submodule]) THEN
    MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`; `ys:C->bool`]
      SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y0")
     (CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2 (LABEL_TAC "yi")
       (CONJUNCTS_THEN2 (LABEL_TAC "ym") (LABEL_TAC "ysm"))))) THEN
    SUBGOAL_THEN `?y:C. y IN ys /\ ~(y = group_id Mb)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(ys = {group_id(Mb:C group)})` THEN
      USE_THEN "y0" MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "sur" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL
     [USE_THEN "yc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    USE_THEN "det" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(act:K->B->B) gm x IN group_carrier Ma /\
      (p:B->C) (act gm x) IN ys`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(eb:A->C->C) ((lam:B->A) ((act:K->B->B) gm x)) ((p:B->C) v) IN ys`
    ASSUME_TAC THENL
     [USE_THEN "nn" (MP_TAC o SPEC `(act:K->B->B) gm x`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`\z:C. z IN ys`; `Mb:C group`; `s:K->bool`;
        `\hm:K. (act':K->C->C) hm ((p:B->C) ((act:K->B->B) gm x))`]
       GROUP_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "y0" ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "ym" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `hm:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:B->C) v IN ys` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(p:B->C) v =
        (eb:A->C->C) (ring_inv k ((lam:B->A) ((act:K->B->B) gm x)))
                     (eb (lam (act gm x)) (p v))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `(lam:B->A) ((act:K->B->B) gm x)`]
          FIELD_MUL_LINV) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`]
          MODULE_MUL_SMUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`ring_inv k ((lam:B->A) ((act:K->B->B) gm x))`;
          `(lam:B->A) ((act:K->B->B) gm x)`; `(p:B->C) v`]) THEN
        ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MODULE_ASM_SIMP_TAC[];
        USE_THEN "ysm" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]];
      ALL_TAC] THEN
    USE_THEN "gen" (MP_TAC o SPEC
     `{x | x IN group_carrier Ma /\ (p:B->C) x IN ys}`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `(Ma:B group,ea:A->B->B)`;
        `(Mb:C group,eb:A->C->C)`; `act:K->B->B`; `act':K->C->C`;
        `p:B->C`; `ys:C->bool`] GROUP_SUBMODULE_PREIMAGE) THEN
      ASM_REWRITE_TAC[FST; group_module_homomorphism];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "onto" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `h:C->C` THEN
  REWRITE_TAC[group_module_homomorphism; module_homomorphism; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hlin")) (LABEL_TAC "heq")) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier Mb ==> (h:C->C) x IN group_carrier Mb) /\
    h(group_id Mb) = group_id Mb`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (Mb:C group,Mb) (h:C->C)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y:C. y IN group_carrier Mb /\ ~(y = group_id Mb)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~trivial_group(Mb:C group)` THEN
    REWRITE_TAC[trivial_group] THEN
    MP_TAC(ISPEC `Mb:C group` GROUP_ID) THEN SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "sur" (MP_TAC o SPEC `y:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  USE_THEN "det" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(act:K->B->B) gm x IN group_carrier Ma` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `xa = (act:K->B->B) gm x` THEN
  USE_THEN "sur" (MP_TAC o SPEC `(h:C->C) ((p:B->C) xa)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xb:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier Mb
        ==> (eb:A->C->C) (ring_inv k ((lam:B->A) xa)) (eb (lam xa) z) = z`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(lam:B->A) xa`] FIELD_MUL_LINV) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_inv k ((lam:B->A) xa)`; `(lam:B->A) xa`; `z:C`]) THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(eb:A->C->C) ((lam:B->A) xa) ((h:C->C) ((p:B->C) v)) =
    eb (lam(xb:B)) (p v)`
  (LABEL_TAC "key") THENL
   [TRANS_TAC EQ_TRANS
     `(h:C->C) (group_sum Mb s
         (\gm:K. (act':K->C->C) gm ((p:B->C) xa)))` THEN
    CONJ_TAC THENL
     [USE_THEN "nn" (MP_TAC o SPEC `xa:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "hlin" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      USE_THEN "nn" (MP_TAC o SPEC `xb:B`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`Mb:C group`; `Mb:C group`; `h:C->C`; `s:K->bool`;
        `\gm:K. (act':K->C->C) gm ((p:B->C) xa)`]
       GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `hm:K` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_mul k (ring_inv k ((lam:B->A) xa)) (lam(xb:B))` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV; ALL_TAC] THEN
    USE_THEN "lamc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:C->C) ((p:B->C) v) = (eb:A->C->C) c (p v)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(eb:A->C->C) (ring_inv k ((lam:B->A) xa))
                   (eb (lam xa) ((h:C->C) ((p:B->C) v)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "inv" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      USE_THEN "key" SUBST1_TAC THEN EXPAND_TAC "c" THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `Mb:C group`; `eb:A->C->C`]
        MODULE_MUL_SMUL) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_INV THEN USE_THEN "lamc" MATCH_MP_TAC;
        USE_THEN "lamc" MATCH_MP_TAC;
        FIRST_ASSUM MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule k G (Mb:C group,eb:A->C->C) (act':K->C->C)
      {y | y IN group_carrier Mb /\ (h:C->C) y = eb (c:A) y}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `(Mb:C group,eb:A->C->C)`; `(Mb:C group,eb:A->C->C)`;
        `h:C->C`; `(eb:A->C->C) c`] SUBMODULE_EQUALIZER) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
      ASM_REWRITE_TAC[module_homomorphism];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "gen" (MP_TAC o SPEC
   `{x | x IN group_carrier Ma /\
         (p:B->C) x IN
         {y | y IN group_carrier Mb /\ (h:C->C) y = (eb:A->C->C) c y}}`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `(Ma:B group,ea:A->B->B)`;
        `(Mb:C group,eb:A->C->C)`; `act:K->B->B`; `act':K->C->C`;
        `p:B->C`;
        `{y | y IN group_carrier Mb /\ (h:C->C) y = (eb:A->C->C) c y}`]
       GROUP_SUBMODULE_PREIMAGE) THEN
      ASM_REWRITE_TAC[FST; group_module_homomorphism];
      ASM_SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  USE_THEN "sur" (MP_TAC o SPEC `z:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xz:B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `xz:B` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* The permutation module of a finite                                        *)
(* G-set xs over a field k: the functions xs -> k, that is,                  *)
(* product_module xs (\x. ring_module k) (the library's permutation module   *)
(* with coefficients in the trivial module), with (gm f)(x) = f(gm^-1 x).    *)
(* Its augmentation submodule (the functions of sum 0), its constants, and   *)
(* the quotient of the first by the second when the number of points is 0 in *)
(* k (the "heart" of the permutation module, in Mortimer's terminology).     *)
(* An action act is the permutation action of a group action a if            *)
(*   !gm f. gm IN group_carrier G                                            *)
(*          ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x))     *)
(* (the form of the hypothesis throughout).                                  *)
(* ========================================================================= *)

let permutation_augmentation = new_definition
 `permutation_augmentation (xs:P->bool) (k:A ring) =
        {f | f IN group_carrier(FST(product_module xs
                                     (\x:P. ring_module k))) /\
             ring_sum k xs f = ring_0 k}`;;

let permutation_constants = new_definition
 `permutation_constants (xs:P->bool) (k:A ring) =
        {RESTRICTION xs (\x:P. c) | c | c IN ring_carrier k}`;;

let permutation_augmentation_module = new_definition
 `permutation_augmentation_module (xs:P->bool) (k:A ring) =
        (subgroup_generated (FST(product_module xs (\x:P. ring_module k)))
                            (permutation_augmentation xs k),
         SND(product_module xs (\x:P. ring_module k)))`;;

let permutation_heart_module = new_definition
 `permutation_heart_module (xs:P->bool) (k:A ring) =
        quotient_module (permutation_augmentation_module xs k)
                        (permutation_constants xs k)`;;

(* ------------------------------------------------------------------------- *)
(* The module of functions: carrier, operations, extensionality; it is the   *)
(* free module on xs when xs is finite.                                      *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_MODULE_CARRIER = prove
 (`!(xs:P->bool) (k:A ring) f.
        f IN group_carrier(FST(product_module xs (\x:P. ring_module k))) <=>
        EXTENSIONAL xs f /\ (!x. x IN xs ==> f x IN ring_carrier k)`,
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; FST;
              RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT]);;

let PERMUTATION_MODULE_OPERATIONS = prove
 (`(!(xs:P->bool) (k:A ring).
        group_id(FST(product_module xs (\x:P. ring_module k))) =
        RESTRICTION xs (\x. ring_0 k)) /\
   (!(xs:P->bool) (k:A ring) f.
        group_inv(FST(product_module xs (\x:P. ring_module k))) f =
        RESTRICTION xs (\x. ring_neg k (f x))) /\
   (!(xs:P->bool) (k:A ring) f h.
        group_mul(FST(product_module xs (\x:P. ring_module k))) f h =
        RESTRICTION xs (\x. ring_add k (f x) (h x))) /\
   (!(xs:P->bool) (k:A ring) c f.
        SND(product_module xs (\x:P. ring_module k)) c f =
        RESTRICTION xs (\x. ring_mul k c (f x)))`,
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; FST; SND;
              RING_ADDITIVE_GROUP]);;

let PERMUTATION_MODULE_FREE = prove
 (`!(xs:P->bool) (k:A ring).
        FINITE xs
        ==> product_module xs (\x:P. ring_module k) = free_module k xs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[free_module] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_MODULE_EQ_PRODUCT_MODULE THEN
  ASM_REWRITE_TAC[]);;

let PERMUTATION_MODULE_EQ = prove
 (`!(xs:P->bool) (k:A ring) f h.
        f IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        h IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        (!x. x IN xs ==> f x = h x)
        ==> f = h`,
  REWRITE_TAC[PERMUTATION_MODULE_CARRIER] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `xs:P->bool` THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN]);;

(* ------------------------------------------------------------------------- *)
(* The functions on a G-set form a G-module (the proof is that of the local  *)
(* lemma gc316_gmod of FLT/cohshapiroind.ml).                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_PERMUTATION_FUNCTIONS = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)).
        group_action G xs a /\
        (!gm f. gm IN group_carrier G
                ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x)))
        ==> group_module k G (product_module xs (\x:P. ring_module k)) act`,
  let contr = REPEAT(FIRST_ASSUM(fun th -> FIRST_ASSUM(fun th' ->
     if concl th' = mk_neg(concl th) then CONTR_TAC(MP (NOT_ELIM th') th)
     else NO_TAC))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!gm x. gm IN group_carrier G /\ x IN xs
           ==> (a:K->P->P) (group_inv G gm) x IN xs`
  ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[group_module; group_action] THEN
  SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
  SIMP_TAC[GROUP_ID; GROUP_MUL; GROUP_INV] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL] THEN
  REWRITE_TAC[GEN_REWRITE_RULE LAND_CONV [IN] (SPEC_ALL IN_EXTENSIONAL);
              FUN_EQ_THM; RESTRICTION] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_INV_MUL; GROUP_INV; GROUP_MUL;
               GROUP_ID] THEN
  REPEAT COND_CASES_TAC THEN contr THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GROUP_ID;
               RING_0; RING_NEG; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the values: a linear map to k, invariant under the action.     *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_PERMUTATION_SUM = prove
 (`!(xs:P->bool) (k:A ring).
        FINITE xs
        ==> module_homomorphism k
             (product_module xs (\x:P. ring_module k),ring_module k)
             (ring_sum k xs)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; SUBSET; FORALL_IN_IMAGE;
              PERMUTATION_MODULE_CARRIER] THEN
  REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP; RING_SUM] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:P->A`; `h:P->A`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k xs (\x:P. ring_add k ((f:P->A) x) (h x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:A`; `f:P->A`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `ring_sum k xs (\x:P. ring_mul k c ((f:P->A) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[]]]);;

let PERMUTATION_SUM_ACTION = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P) gm (f:P->A).
        group_action G xs a /\ FINITE xs /\ gm IN group_carrier G
        ==> ring_sum k xs (RESTRICTION xs (\x. f (a gm x))) =
            ring_sum k xs f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE ((a:K->P->P) gm) xs = xs` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_action];
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      EXISTS_TAC `(a:K->P->P) (group_inv G gm) x` THEN
      ASM_SMT_TAC[GROUP_ACTION_RINV; group_action; GROUP_INV]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum k (IMAGE ((a:K->P->P) gm) xs) (f:P->A)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `(a:K->P->P) gm`; `f:P->A`; `xs:P->bool`]
    RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_ACTION_LINV]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The sum is a G-homomorphism to the trivial module, the constant functions *)
(* are the image of one from it: the augmentation submodule and the          *)
(* constants are G-submodules, and G acts trivially on the constants.        *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_HOMOMORPHISM_PERMUTATION_SUM = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)).
        group_action G xs a /\ FINITE xs /\
        (!gm f. gm IN group_carrier G
                ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x)))
        ==> group_module_homomorphism k G
             (product_module xs (\x:P. ring_module k),ring_module k)
             (act,(\(gm:K) (c:A). c)) (ring_sum k xs)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_module_homomorphism;
               MODULE_HOMOMORPHISM_PERMUTATION_SUM] THEN
  MAP_EVERY X_GEN_TAC [`gm:K`; `f:P->A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC PERMUTATION_SUM_ACTION THEN
  EXISTS_TAC `G:K group` THEN ASM_SIMP_TAC[GROUP_INV]);;

let GROUP_SUBMODULE_PERMUTATION_AUGMENTATION = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)).
        group_action G xs a /\ FINITE xs /\
        (!gm f. gm IN group_carrier G
                ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x)))
        ==> group_submodule k G (product_module xs (\x:P. ring_module k)) act
              (permutation_augmentation xs k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `permutation_augmentation (xs:P->bool) (k:A ring) =
    group_kernel (FST(product_module xs (\x:P. ring_module k)),
                  FST(ring_module k)) (ring_sum k xs)`
  SUBST1_TAC THENL
   [REWRITE_TAC[permutation_augmentation; group_kernel; ring_module; FST;
                RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUBMODULE_KERNEL THEN
  EXISTS_TAC `\(gm:K) (c:A). c` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_PERMUTATION_FUNCTIONS THEN
    EXISTS_TAC `a:K->P->P` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN REWRITE_TAC[MODULE_RING_MODULE];
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_PERMUTATION_SUM THEN
    EXISTS_TAC `a:K->P->P` THEN ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_HOMOMORPHISM_PERMUTATION_CONSTANT = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)).
        group_action G xs a /\
        (!gm f. gm IN group_carrier G
                ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x)))
        ==> group_module_homomorphism k G
             (ring_module k,product_module xs (\x:P. ring_module k))
             ((\(gm:K) (c:A). c),act) (\c. RESTRICTION xs (\x:P. c))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; PERMUTATION_MODULE_CARRIER;
              SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION] THEN
  MAP_EVERY X_GEN_TAC [`gm:K`; `c:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:P` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:K->P->P) (group_inv G gm) y IN xs` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_action; GROUP_INV]; ASM_REWRITE_TAC[RESTRICTION]]);;

let GROUP_SUBMODULE_PERMUTATION_CONSTANTS = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)).
        group_action G xs a /\
        (!gm f. gm IN group_carrier G
                ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x)))
        ==> group_submodule k G (product_module xs (\x:P. ring_module k)) act
              (permutation_constants xs k) /\
            (!gm f. gm IN group_carrier G /\ f IN permutation_constants xs k
                    ==> act gm f = f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`]
   GROUP_MODULE_HOMOMORPHISM_PERMUTATION_CONSTANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `permutation_constants (xs:P->bool) (k:A ring) =
      group_image (FST(ring_module k),
                   FST(product_module xs (\x:P. ring_module k)))
                  (\c. RESTRICTION xs (\x:P. c))`
    SUBST1_TAC THENL
     [REWRITE_TAC[permutation_constants; group_image; ring_module; FST;
                  RING_ADDITIVE_GROUP; SIMPLE_IMAGE];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMAGE THEN
    EXISTS_TAC `\(gm:K) (c:A). c` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN REWRITE_TAC[MODULE_RING_MODULE];
      MATCH_MP_TAC GROUP_MODULE_PERMUTATION_FUNCTIONS THEN
      EXISTS_TAC `a:K->P->P` THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
    REWRITE_TAC[permutation_constants; IN_ELIM_THM; ring_module; FST;
                RING_ADDITIVE_GROUP] THEN
    MESON_TAC[]]);;

let PERMUTATION_CONSTANTS_SUBSET_AUGMENTATION = prove
 (`!(xs:P->bool) (k:A ring).
        FINITE xs /\ ring_of_num k (CARD xs) = ring_0 k
        ==> permutation_constants xs k SUBSET permutation_augmentation xs k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; permutation_constants; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[permutation_augmentation; IN_ELIM_THM;
              PERMUTATION_MODULE_CARRIER] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS `ring_sum k xs (\x:P. (c:A))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[RING_SUM_CONST; RING_MUL_LZERO]]);;

let FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN = prove
 (`!r (M:B group#(A->B->B)).
        field r /\ module r M /\ finitely_generated_module r M
        ==> ?b. FINITE b /\ module_basis r M b`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MESON_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS]);;

(* ------------------------------------------------------------------------- *)
(* The augmentation sequence 0 -> augmentation -> k[xs] -> k -> 0 as a short *)
(* exact sequence of G-modules with finite bases (in the form of the         *)
(* hypotheses of the devissage of eigenclasses along a submodule).           *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_SUM_SURJECTIVE = prove
 (`!(xs:P->bool) (k:A ring).
        FINITE xs /\ ~(xs = {})
        ==> IMAGE (ring_sum k xs)
                  (group_carrier(FST(product_module xs
                                      (\x:P. ring_module k)))) =
            ring_carrier k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_SUM] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `y:P`) THEN
  REWRITE_TAC[IN_IMAGE; PERMUTATION_MODULE_CARRIER] THEN
  EXISTS_TAC `RESTRICTION xs (\x:P. if x = y then (c:A) else ring_0 k)` THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k xs (\x:P. if x = y then (c:A) else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM_DELTA];
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION]];
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]]);;

let FINITELY_GENERATED_PERMUTATION_MODULE = prove
 (`!(xs:P->bool) (k:A ring).
        FINITE xs
        ==> module k (product_module xs (\x:P. ring_module k)) /\
            finitely_generated_module k
             (product_module xs (\x:P. ring_module k))`,
  SIMP_TAC[PERMUTATION_MODULE_FREE; FINITELY_GENERATED_FREE_MODULE;
           MODULE_FREE_MODULE]);;

let PERMUTATION_AUGMENTATION_SEQUENCE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)).
        field k /\ group_action G xs a /\ FINITE xs /\ ~(xs = {}) /\
        (!gm f. gm IN group_carrier G
                ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x)))
        ==> group_module k G (permutation_augmentation_module xs k) act /\
            group_module k G (product_module xs (\x:P. ring_module k)) act /\
            group_module k G (ring_module k) (\(gm:K) (c:A). c) /\
            (?b. FINITE b /\
                 module_basis k (permutation_augmentation_module xs k) b) /\
            (?b. FINITE b /\
                 module_basis k (product_module xs (\x:P. ring_module k))
                              b) /\
            (?b. FINITE b /\ module_basis k (ring_module k) b) /\
            group_module_homomorphism k G
             (permutation_augmentation_module xs k,
              product_module xs (\x:P. ring_module k))
             (act,act) (\f. f) /\
            group_module_homomorphism k G
             (product_module xs (\x:P. ring_module k),ring_module k)
             (act,(\(gm:K) (c:A). c)) (ring_sum k xs) /\
            short_exact_module_sequence k
             (permutation_augmentation_module xs k,
              product_module xs (\x:P. ring_module k),ring_module k)
             ((\f. f),ring_sum k xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_SUBMODULE_PERMUTATION_AUGMENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_MODULE_HOMOMORPHISM_PERMUTATION_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `product_module xs (\x:P. ring_module (k:A ring))`;
    `act:K->(P->A)->(P->A)`;
    `permutation_augmentation (xs:P->bool) (k:A ring)`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM permutation_augmentation_module] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    FINITELY_GENERATED_PERMUTATION_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `submodule k (product_module xs (\x:P. ring_module (k:A ring)))
              (permutation_augmentation xs k) /\
    permutation_augmentation xs k subgroup_of
    FST(product_module xs (\x:P. ring_module (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_submodule; GROUP_SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `product_module xs (\x:P. ring_module (k:A ring))`;
    `permutation_augmentation (xs:P->bool) (k:A ring)`]
   MODULE_DIMENSION_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM permutation_augmentation_module] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `module k (permutation_augmentation_module (xs:P->bool) (k:A ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN REWRITE_TAC[MODULE_RING_MODULE];
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_DIMENSION_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
     (permutation_augmentation_module xs k,
      product_module xs (\x:P. ring_module (k:A ring))) (\f. f) /\
    module_homomorphism k
     (product_module xs (\x:P. ring_module (k:A ring)),ring_module k)
     (ring_sum k xs)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EXACTNESS_GEN; MODULE_EPIMORPHISM_GEN] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [SIMP_TAC[];
    REWRITE_TAC[group_image; group_kernel; IMAGE_ID;
                permutation_augmentation_module; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[permutation_augmentation; ring_module; FST;
                RING_ADDITIVE_GROUP];
    MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`] PERMUTATION_SUM_SURJECTIVE) THEN
    ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* When the number of points is 0 in k the constants lie in the augmentation *)
(* submodule: the heart sequence 0 -> k -> augmentation -> heart -> 0.       *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_HEART_SEQUENCE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)).
        field k /\ group_action G xs a /\ FINITE xs /\ ~(xs = {}) /\
        ring_of_num k (CARD xs) = ring_0 k /\
        (!gm f. gm IN group_carrier G
                ==> act gm f = RESTRICTION xs (\x. f (a (group_inv G gm) x)))
        ==> group_module k G (ring_module k) (\(gm:K) (c:A). c) /\
            group_module k G (permutation_augmentation_module xs k) act /\
            group_module k G (permutation_heart_module xs k)
             (group_quotient_module_action
               (permutation_augmentation_module xs k)
               (permutation_constants xs k) act) /\
            (?b. FINITE b /\ module_basis k (ring_module k) b) /\
            (?b. FINITE b /\
                 module_basis k (permutation_augmentation_module xs k) b) /\
            (?b. FINITE b /\
                 module_basis k (permutation_heart_module xs k) b) /\
            group_module_homomorphism k G
             (ring_module k,permutation_augmentation_module xs k)
             ((\(gm:K) (c:A). c),act) (\c. RESTRICTION xs (\x:P. c)) /\
            group_module_homomorphism k G
             (permutation_augmentation_module xs k,
              permutation_heart_module xs k)
             (act,
              group_quotient_module_action
               (permutation_augmentation_module xs k)
               (permutation_constants xs k) act)
             (right_coset (FST(permutation_augmentation_module xs k))
                          (permutation_constants xs k)) /\
            short_exact_module_sequence k
             (ring_module k,permutation_augmentation_module xs k,
              permutation_heart_module xs k)
             ((\c. RESTRICTION xs (\x:P. c)),
              right_coset (FST(permutation_augmentation_module xs k))
                          (permutation_constants xs k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] PERMUTATION_AUGMENTATION_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_SUBMODULE_PERMUTATION_CONSTANTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_SUBMODULE_PERMUTATION_AUGMENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_CONSTANTS_SUBSET_AUGMENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_submodule k G
     (permutation_augmentation_module (xs:P->bool) (k:A ring))
     (act:K->(P->A)->(P->A)) (permutation_constants xs k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[permutation_augmentation_module] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:K group`;
      `FST(product_module xs (\x:P. ring_module (k:A ring)))`;
      `SND(product_module xs (\x:P. ring_module (k:A ring)))`;
      `act:K->(P->A)->(P->A)`;
      `permutation_augmentation (xs:P->bool) (k:A ring)`;
      `permutation_constants (xs:P->bool) (k:A ring)`]
     GROUP_SUBMODULE_OF_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (permutation_augmentation_module (xs:P->bool) (k:A ring)) /\
    finitely_generated_module k (permutation_augmentation_module xs k) /\
    submodule k (permutation_augmentation_module xs k)
              (permutation_constants xs k) /\
    permutation_constants xs k subgroup_of
    FST(permutation_augmentation_module xs k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[group_module];
      ASM_SMT_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED];
      ASM_SMT_TAC[group_submodule];
      ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `act:K->(P->A)->(P->A)`;
    `permutation_constants (xs:P->bool) (k:A ring)`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM permutation_heart_module] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    MP_TAC(el 5 (CONJUNCTS th))) THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EXACTNESS_GEN; MODULE_EPIMORPHISM_GEN] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 6 (CONJUNCTS th)) THEN
    MP_TAC(REWRITE_RULE[group_image; IMAGE_ID; FST]
            (el 4 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL
   [`FST(permutation_augmentation_module (xs:P->bool) (k:A ring))`;
    `permutation_constants (xs:P->bool) (k:A ring)`]
   CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `module k (permutation_heart_module (xs:P->bool) (k:A ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `permutation_constants (xs:P->bool) (k:A ring)`]
   MODULE_DIMENSION_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM permutation_heart_module] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_module_homomorphism k G
     (ring_module k,permutation_augmentation_module xs k)
     ((\(gm:K) (c:A). c),(act:K->(P->A)->(P->A)))
     (\c. RESTRICTION xs (\x:P. c))`
  ASSUME_TAC THENL
   [REWRITE_TAC[permutation_augmentation_module] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_PERMUTATION_CONSTANT THEN
      EXISTS_TAC `a:K->P->P` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
      MP_TAC(ASSUME
       `permutation_constants (xs:P->bool) (k:A ring) SUBSET
        permutation_augmentation xs k`) THEN
      REWRITE_TAC[permutation_constants; SIMPLE_IMAGE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
     (ring_module k,permutation_augmentation_module xs k)
     (\c:A. RESTRICTION xs (\x:P. c))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_module_homomorphism k G
       (ring_module k,permutation_augmentation_module xs k)
       ((\(gm:K) (c:A). c),(act:K->(P->A)->(P->A)))
       (\c. RESTRICTION xs (\x:P. c))` THEN
    REWRITE_TAC[group_module_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EXACTNESS_GEN; MODULE_EPIMORPHISM_GEN] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    UNDISCH_TAC `~(xs:P->bool = {})` THEN SET_TAC[];
    ASM_REWRITE_TAC[group_image] THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP;
                permutation_constants; SIMPLE_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Dimensions: the augmentation submodule has codimension 1, the heart       *)
(* codimension 2 (the sequences are used with a trivial group).              *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_AUGMENTATION_DIMENSION = prove
 (`!(xs:P->bool) (k:A ring).
        field k /\ FINITE xs /\ ~(xs = {})
        ==> module k (permutation_augmentation_module xs k) /\
            finitely_generated_module k
             (permutation_augmentation_module xs k) /\
            module_dimension k (permutation_augmentation_module xs k) + 1 =
            CARD xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `singleton_group T`; `xs:P->bool`; `\(gm:bool) (x:P). x`;
    `\(gm:bool) (f:P->A). RESTRICTION xs (\x. f x)`]
   PERMUTATION_AUGMENTATION_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[group_action]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(last(CONJUNCTS th)) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP GROUP_MODULE_ACTION
                          (hd(CONJUNCTS th))))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    FINITELY_GENERATED_PERMUTATION_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_dimension k (product_module xs (\x:P. ring_module (k:A ring))) =
    CARD xs`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERMUTATION_MODULE_FREE; MODULE_DIMENSION_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `product_module xs (\x:P. ring_module (k:A ring))`;
    `ring_module (k:A ring)`; `\f:P->A. f`;
    `ring_sum (k:A ring) (xs:P->bool)`]
   SHORT_EXACT_MODULE_SEQUENCE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_DIMENSION_RING_MODULE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let PERMUTATION_HEART_DIMENSION = prove
 (`!(xs:P->bool) (k:A ring).
        field k /\ FINITE xs /\ ~(xs = {}) /\
        ring_of_num k (CARD xs) = ring_0 k
        ==> module k (permutation_heart_module xs k) /\
            finitely_generated_module k (permutation_heart_module xs k) /\
            module_dimension k (permutation_heart_module xs k) + 2 =
            CARD xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `singleton_group T`; `xs:P->bool`; `\(gm:bool) (x:P). x`;
    `\(gm:bool) (f:P->A). RESTRICTION xs (\x. f x)`]
   PERMUTATION_HEART_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[group_action]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(last(CONJUNCTS th)) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP GROUP_MODULE_ACTION
                          (el 2 (CONJUNCTS th))))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_module (k:A ring)`;
    `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `permutation_heart_module (xs:P->bool) (k:A ring)`;
    `\c:A. RESTRICTION xs (\x:P. c)`;
    `right_coset (FST(permutation_augmentation_module (xs:P->bool)
                        (k:A ring))) (permutation_constants xs k)`]
   SHORT_EXACT_MODULE_SEQUENCE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_DIMENSION_RING_MODULE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `module_dimension k (permutation_augmentation_module (xs:P->bool)
                         (k:A ring)) + 1 = CARD xs` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Characters. The trace of a group element on the functions is the number   *)
(* of its fixed points (as a sum of ones); on the augmentation submodule it  *)
(* is one less, on the heart two less (additivity of traces).                *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_MODULE_TRACE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) gm.
        ~(ring_1 k = ring_0 k) /\ group_action G xs a /\ FINITE xs /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        gm IN group_carrier G
        ==> module_trace k (product_module xs (\x:P. ring_module k))
                         (act gm) =
            ring_sum k xs (\x. if a gm x = x then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PERMUTATION_MODULE_FREE] THEN
  REWRITE_TAC[group_module] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xs:P->bool`; `(act:K->(P->A)->(P->A)) gm`]
    FREE_MODULE_TRACE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(a:K->P->P) (group_inv G gm) x IN xs /\
    (a (group_inv G gm) x = x <=> a gm x = x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_action; GROUP_INV; GROUP_ACTION_LINV;
                  GROUP_ACTION_RINV];
    ASM_REWRITE_TAC[RESTRICTION; free_module_basis]]);;

let MODULE_TRACE_RING_MODULE_ID = prove
 (`!k:A ring. field k ==> module_trace k (ring_module k) (\c. c) = ring_1 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_module (k:A ring)`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_DIMENSION_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_module (k:A ring)`; `b:A->bool`]
    MODULE_TRACE_ID) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`;
    `b:A->bool`] MODULE_DIMENSION_EQ_CARD) THEN
  ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE;
               MODULE_DIMENSION_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_NUM_1]);;

let PERMUTATION_AUGMENTATION_TRACE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) gm.
        field k /\ group_action G xs a /\ FINITE xs /\ ~(xs = {}) /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        gm IN group_carrier G
        ==> module_trace k (product_module xs (\x:P. ring_module k))
                         (act gm) =
            ring_add k
             (module_trace k (permutation_augmentation_module xs k) (act gm))
             (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] PERMUTATION_AUGMENTATION_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0;1;7;8]) THEN
  SUBGOAL_THEN
   `module k (permutation_augmentation_module (xs:P->bool) (k:A ring)) /\
    module_homomorphism k
     (permutation_augmentation_module xs k,
      permutation_augmentation_module xs k)
     ((act:K->(P->A)->(P->A)) gm) /\
    module_homomorphism k
     (product_module xs (\x:P. ring_module k),
      product_module xs (\x:P. ring_module k)) (act gm) /\
    (!f. f IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
         ==> ring_sum k xs (act gm f) = ring_sum k xs f)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [group_module; group_module_homomorphism]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `product_module xs (\x:P. ring_module (k:A ring))`;
    `ring_module (k:A ring)`; `\f:P->A. f`;
    `ring_sum (k:A ring) (xs:P->bool)`;
    `(act:K->(P->A)->(P->A)) gm`; `(act:K->(P->A)->(P->A)) gm`;
    `\c:A. c`] MODULE_TRACE_SHORT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID;
                 FINITELY_GENERATED_PERMUTATION_MODULE];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULE_TRACE_RING_MODULE_ID]]);;

let PERMUTATION_HEART_TRACE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) gm.
        field k /\ group_action G xs a /\ FINITE xs /\ ~(xs = {}) /\
        ring_of_num k (CARD xs) = ring_0 k /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        gm IN group_carrier G
        ==> module_trace k (permutation_augmentation_module xs k) (act gm) =
            ring_add k (ring_1 k)
             (module_trace k (permutation_heart_module xs k)
               (group_quotient_module_action
                 (permutation_augmentation_module xs k)
                 (permutation_constants xs k) act gm))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "actf" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] PERMUTATION_HEART_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [1;2;7;8]) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module k (permutation_heart_module (xs:P->bool) (k:A ring)) /\
    module_homomorphism k
     (permutation_augmentation_module xs k,
      permutation_augmentation_module xs k)
     ((act:K->(P->A)->(P->A)) gm) /\
    module_homomorphism k
     (permutation_heart_module xs k,permutation_heart_module xs k)
     (group_quotient_module_action
       (permutation_augmentation_module xs k)
       (permutation_constants xs k) act gm)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_module]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. (act:K->(P->A)->(P->A)) gm (RESTRICTION xs (\x:P. c)) =
          RESTRICTION xs (\x. c)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:K->P->P) (group_inv G gm) y IN xs` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_action; GROUP_INV]; ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  REMOVE_THEN "actf" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(permutation_augmentation_module xs k))
        ==> group_quotient_module_action
             (permutation_augmentation_module xs k)
             (permutation_constants xs k) (act:K->(P->A)->(P->A)) gm
             (right_coset (FST(permutation_augmentation_module xs k))
                          (permutation_constants xs k) f) =
            right_coset (FST(permutation_augmentation_module (xs:P->bool)
                               (k:A ring)))
                        (permutation_constants xs k) (act gm f)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_module_homomorphism k G
       (permutation_augmentation_module xs k,
        permutation_heart_module (xs:P->bool) (k:A ring))
       ((act:K->(P->A)->(P->A)),
        group_quotient_module_action
         (permutation_augmentation_module xs k)
         (permutation_constants xs k) act)
       (right_coset (FST(permutation_augmentation_module xs k))
                    (permutation_constants xs k))` THEN
    REWRITE_TAC[group_module_homomorphism] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_module (k:A ring)`;
    `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `permutation_heart_module (xs:P->bool) (k:A ring)`;
    `\c:A. RESTRICTION xs (\x:P. c)`;
    `right_coset (FST(permutation_augmentation_module (xs:P->bool)
                        (k:A ring))) (permutation_constants xs k)`;
    `\c:A. c`; `(act:K->(P->A)->(P->A)) gm`;
    `group_quotient_module_action
      (permutation_augmentation_module (xs:P->bool) (k:A ring))
      (permutation_constants xs k) (act:K->(P->A)->(P->A)) gm`]
   MODULE_TRACE_SHORT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULE_TRACE_RING_MODULE_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The augmentation module in coordinates, and sums of translates under a    *)
(* finite set sg of group elements ("norms"): pointwise, and when sg         *)
(* permutes a part om of the points simply transitively and fixes the rest.  *)
(* ------------------------------------------------------------------------- *)

let IN_PERMUTATION_AUGMENTATION = prove
 (`!(xs:P->bool) (k:A ring) f.
        f IN permutation_augmentation xs k <=>
        EXTENSIONAL xs f /\ (!x. x IN xs ==> f x IN ring_carrier k) /\
        ring_sum k xs f = ring_0 k`,
  REWRITE_TAC[permutation_augmentation; IN_ELIM_THM;
              PERMUTATION_MODULE_CARRIER; CONJ_ASSOC]);;

let PERMUTATION_AUGMENTATION_SUBMODULE = prove
 (`!(xs:P->bool) (k:A ring).
        FINITE xs
        ==> submodule k (product_module xs (\x:P. ring_module k))
                      (permutation_augmentation xs k) /\
            permutation_augmentation xs k subgroup_of
            FST(product_module xs (\x:P. ring_module k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `singleton_group T`; `xs:P->bool`; `\(gm:bool) (x:P). x`;
    `\(gm:bool) (f:P->A). RESTRICTION xs (\x. f x)`]
   GROUP_SUBMODULE_PERMUTATION_AUGMENTATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[group_action]; ALL_TAC] THEN
  SMT_TAC[group_submodule; GROUP_SUBMODULE_IMP_SUBGROUP]);;

let PERMUTATION_AUGMENTATION_MODULE = prove
 (`!(xs:P->bool) (k:A ring).
        FINITE xs
        ==> group_carrier(FST(permutation_augmentation_module xs k)) =
            permutation_augmentation xs k /\
            group_id(FST(permutation_augmentation_module xs k)) =
            RESTRICTION xs (\x. ring_0 k) /\
            (!f h. group_mul(FST(permutation_augmentation_module xs k)) f h =
                   RESTRICTION xs (\x. ring_add k (f x) (h x))) /\
            (!c f. SND(permutation_augmentation_module xs k) c f =
                   RESTRICTION xs (\x. ring_mul k c (f x)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[permutation_augmentation_module; FST; SND;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               PERMUTATION_AUGMENTATION_SUBMODULE;
               CONJUNCT2 SUBGROUP_GENERATED; PERMUTATION_MODULE_OPERATIONS]);;

let PERMUTATION_NORM_APPLY = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) (sg:K->bool) f y.
        group_action G xs a /\ FINITE xs /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        FINITE sg /\ sg SUBSET group_carrier G /\
        f IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        y IN xs
        ==> group_sum (FST(product_module xs (\x:P. ring_module k))) sg
                      (\s. act s f) y =
            ring_sum k sg (\s. f (a (group_inv G s) y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "clo" o el 1 o CONJUNCTS o
             MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `!s:K. s IN sg ==> s IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `xs:P->bool`; `sg:K->bool`;
    `\s:K. (act:K->(P->A)->(P->A)) s f`; `y:P`]
   FREE_MODULE_GROUP_SUM_APPLY) THEN
  REWRITE_TAC[GSYM(MATCH_MP PERMUTATION_MODULE_FREE
                    (ASSUME `FINITE(xs:P->bool)`))] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    USE_THEN "clo" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[RESTRICTION]);;

let PERMUTATION_REGULAR_SUM = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P) (sg:K->bool)
    (om:P->bool) (f:P->A) y.
        group_action G xs a /\ FINITE sg /\ sg SUBSET group_carrier G /\
        om SUBSET xs /\ y IN om /\
        (!s x. s IN sg /\ x IN xs /\ ~(x IN om) ==> a s x = x) /\
        (!s s'. s IN sg /\ s' IN sg /\
                a (group_inv G s) y = a (group_inv G s') y
                ==> s = s') /\
        (!z. z IN om ==> ?s. s IN sg /\ a (group_inv G s) y = z)
        ==> ring_sum k sg (\s. f (a (group_inv G s) y)) = ring_sum k om f /\
            CARD sg = CARD om`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s:K. s IN sg ==> s IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:P. x IN om ==> x IN xs` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\s:K. (a:K->P->P) (group_inv G s) y) sg = om`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(a:K->P->P) (group_inv G s) y IN xs /\
        a s (a (group_inv G s) y) = y`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[group_action; GROUP_INV; GROUP_ACTION_RINV];
        ASM_MESON_TAC[]];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `\s:K. (a:K->P->P) (group_inv G s) y`; `f:P->A`;
      `sg:K->bool`] RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[]]);;

let PERMUTATION_FIXED_SUM = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P) (sg:K->bool)
    (f:P->A) y.
        group_action G xs a /\ FINITE sg /\ sg SUBSET group_carrier G /\
        y IN xs /\ f y IN ring_carrier k /\
        (!s. s IN sg ==> a s y = y)
        ==> ring_sum k sg (\s. f (a (group_inv G s) y)) =
            ring_mul k (ring_of_num k (CARD sg)) (f y)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum k sg (\s:K. (f:P->A) y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(s:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_ACTION_LINV];
    MATCH_MP_TAC RING_SUM_CONST THEN ASM_REWRITE_TAC[]]);;

let GROUP_ACTION_INV_EQ = prove
 (`!G (xs:P->bool) (a:K->P->P) gm x z.
        group_action G xs a /\ gm IN group_carrier G /\ x IN xs /\ z IN xs
        ==> a (group_inv G gm) x IN xs /\
            (a (group_inv G gm) x = z <=> x = a gm z)`,
  SMT_TAC[group_action; GROUP_INV; GROUP_ACTION_LINV;
            GROUP_ACTION_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The augmentation submodule is absolutely irreducible when the number of   *)
(* points is nonzero in k, for a group G that is transitive on xs and        *)
(* contains a finite set su of elements that fix a point z0 and permute the  *)
(* other points simply transitively. The norm of su maps a function f of sum *)
(* 0 to f(z0) v0, v0 = (number of points) delta_z0 - 1; a translate of f is  *)
(* nonzero at z0; the translates of v0 are the n delta_y - 1, which span the *)
(* functions of sum 0.                                                       *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_AUGMENTATION_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) (su:K->bool) (z0:P).
        field k /\ group_action G xs a /\ FINITE xs /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        z0 IN xs /\ (?y. y IN xs /\ ~(y = z0)) /\
        FINITE su /\ su SUBSET group_carrier G /\
        (!s. s IN su ==> a s z0 = z0) /\
        (!y s s'. y IN xs /\ ~(y = z0) /\ s IN su /\ s' IN su /\
                  a (group_inv G s) y = a (group_inv G s') y
                  ==> s = s') /\
        (!y z. y IN xs /\ ~(y = z0) /\ z IN xs /\ ~(z = z0)
               ==> ?s. s IN su /\ a (group_inv G s) y = z) /\
        (!y. y IN xs ==> ?gm. gm IN group_carrier G /\ a gm z0 = y) /\
        ~(ring_of_num k (CARD xs) = ring_0 k)
        ==> absolutely_irreducible_group_module k G
              (permutation_augmentation_module xs k) act`,
  let rl1 = prove
   (`!r c:A. c IN ring_carrier r
             ==> ring_sub r (ring_0 r) c =
                 ring_mul r c (ring_sub r (ring_0 r) (ring_1 r))`,
    RING_TAC)
  and rl7 = prove
   (`!r (c:A) m n.
        c IN ring_carrier r /\ m IN ring_carrier r /\ n IN ring_carrier r /\
        ring_mul r m n = ring_1 r
        ==> ring_sub r c (ring_mul r c m) =
            ring_mul r (ring_mul r c m) (ring_sub r n (ring_1 r))`,
    RING_TAC)
  and rl6 = prove
   (`!r n:A. n IN ring_carrier r
             ==> n = ring_sub r (ring_add r n (ring_1 r)) (ring_1 r)`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "actf")
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y0:P` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fix") (CONJUNCTS_THEN2 (LABEL_TAC "free")
   (CONJUNCTS_THEN2 (LABEL_TAC "trans") (CONJUNCTS_THEN2 (LABEL_TAC "gtrans")
     (LABEL_TAC "nz"))))))))))))) THEN
  SUBGOAL_THEN
   `~(xs:P->bool = {}) /\ ~(ring_1 k = ring_0(k:A ring)) /\
    (!s:K. s IN su ==> s IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; GSYM SUBSET] THEN
    UNDISCH_TAC `(z0:P) IN xs` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:P->A) y.
        y IN xs /\ ~(y = z0)
        ==> ring_sum k su (\s. f ((a:K->P->P) (group_inv G s) y)) =
            ring_sum k (xs DELETE z0) f /\
            CARD(su:K->bool) = CARD(xs DELETE (z0:P))`
  (LABEL_TAC "reg") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC PERMUTATION_REGULAR_SUM THEN EXISTS_TAC `xs:P->bool` THEN
    ASM_REWRITE_TAC[DELETE_SUBSET; IN_DELETE] THEN
    REWRITE_TAC[TAUT `a /\ b /\ ~(b /\ ~c) ==> d <=> a /\ b /\ c ==> d`] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "free" MATCH_MP_TAC THEN
      EXISTS_TAC `y:P` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "trans" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (k:A ring) (CARD(su:K->bool)) =
    ring_sub k (ring_of_num k (CARD(xs:P->bool))) (ring_1 k)`
  (LABEL_TAC "nsu") THENL
   [SUBGOAL_THEN `CARD(xs:P->bool) = CARD(su:K->bool) + 1` SUBST1_TAC THENL
     [USE_THEN "reg" (MP_TAC o SPECL [`\x:P. ring_0 (k:A ring)`; `y0:P`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      ASM_SIMP_TAC[CARD_DELETE] THEN
      MP_TAC(ISPEC `xs:P->bool` CARD_EQ_0) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
      MATCH_MP_TAC rl6 THEN REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] PERMUTATION_AUGMENTATION_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_SUBMODULE_PERMUTATION_AUGMENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "augact" o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `module k (permutation_augmentation_module (xs:P->bool) (k:A ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->A. f IN permutation_augmentation xs k
             ==> f IN group_carrier(FST(product_module xs
                                         (\x:P. ring_module k))) /\
                 (!x. x IN xs ==> f x IN ring_carrier k) /\
                 ring_sum k xs f = ring_0 k`
  (LABEL_TAC "augf") THENL
   [REWRITE_TAC[IN_PERMUTATION_AUGMENTATION; PERMUTATION_MODULE_CARRIER] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `v0 = RESTRICTION xs
          (\x:P. ring_sub (k:A ring)
                   (if x = z0 then ring_of_num k (CARD xs) else ring_0 k)
                   (ring_1 k))` THEN
  SUBGOAL_THEN
   `!x:P. x IN xs
          ==> (v0:P->A) x =
              ring_sub k (if x = z0 then ring_of_num k (CARD xs)
                          else ring_0 k) (ring_1 k)`
  (LABEL_TAC "v0v") THENL
   [EXPAND_TAC "v0" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `(v0:P->A) IN permutation_augmentation xs k`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_PERMUTATION_AUGMENTATION] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "v0" THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM; RING_0];
      TRANS_TAC EQ_TRANS
       `ring_sum (k:A ring) xs
         (\x:P. ring_sub k (if x = z0 then ring_of_num k (CARD xs)
                            else ring_0 k) (ring_1 k))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `\x:P. if x = z0 then ring_of_num k (CARD(xs:P->bool))
               else ring_0 (k:A ring)`;
        `\x:P. ring_1 (k:A ring)`; `xs:P->bool`] RING_SUM_SUB) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_1] THEN GEN_TAC THEN DISCH_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM; RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_OF_NUM; RING_SUM_CONST; RING_1;
                   RING_MUL_RID; RING_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v0:P->A) = RESTRICTION xs (\x:P. ring_0 k))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o C AP_THM `y0:P`) THEN
    ASM_SIMP_TAC[RESTRICTION; RING_SUB_EQ_0; RING_0; RING_1] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:P. x IN xs ==> (v0:P->A) x IN ring_carrier k`
  (LABEL_TAC "v0k") THENL
   [USE_THEN "augf" (MP_TAC o SPEC `v0:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->A.
        f IN permutation_augmentation xs k
        ==> group_sum (FST(permutation_augmentation_module xs k)) su
                      (\gm. (act:K->(P->A)->(P->A)) gm f) =
            RESTRICTION xs (\x. ring_mul k (f z0) ((v0:P->A) x))`
  (LABEL_TAC "normA") THENL
   [X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[permutation_augmentation_module; FST] THEN
    MP_TAC(ISPECL
     [`FST(product_module xs (\x:P. ring_module (k:A ring)))`;
      `permutation_augmentation (xs:P->bool) (k:A ring)`; `su:K->bool`;
      `\gm:K. (act:K->(P->A)->(P->A)) gm f`]
     GROUP_SUM_SUBGROUP_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      USE_THEN "augact" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
    REWRITE_TAC[GROUP_SUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
      `act:K->(P->A)->(P->A)`; `su:K->bool`; `f:P->A`; `x:P`]
     PERMUTATION_NORM_APPLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_CASES_TAC `x:P = z0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`; `su:K->bool`;
        `f:P->A`; `z0:P`] PERMUTATION_FIXED_SUM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "nsu" SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_1];
      USE_THEN "reg" (MP_TAC o SPECL [`f:P->A`; `x:P`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      ASM_SIMP_TAC[RING_SUM_DELETE] THEN MATCH_MP_TAC rl1 THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->A.
        f IN permutation_augmentation xs k /\
        ~(f = RESTRICTION xs (\x:P. ring_0 k))
        ==> ?gm. gm IN group_carrier G /\
                 ~((act:K->(P->A)->(P->A)) gm f z0 = ring_0 k)`
  (LABEL_TAC "det") THENL
   [X_GEN_TAC `f:P->A` THEN STRIP_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `?y:P. y IN xs /\ ~((f:P->A) y = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
      PURE_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((f:P->A) = RESTRICTION xs (\x:P. ring_0 k))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
      MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION; RING_0];
      ALL_TAC] THEN
    USE_THEN "gtrans" (MP_TAC o SPEC `y:P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `hm:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `group_inv G (hm:K)` THEN
    USE_THEN "actf" (fun th ->
      ASM_SIMP_TAC[th; GROUP_INV; RESTRICTION; GROUP_INV_INV]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. group_submodule k G (permutation_augmentation_module xs k)
                        (act:K->(P->A)->(P->A)) w /\
        (v0:P->A) IN w
        ==> w = permutation_augmentation xs k`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `w:(P->A)->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wg") o
      GEN_REWRITE_RULE I [group_submodule]) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `subgroup_generated (FST(product_module xs (\x:P. ring_module k)))
                          (permutation_augmentation xs (k:A ring))`;
      `SND(product_module xs (\x:P. ring_module (k:A ring)))`;
      `w:(P->A)->bool`] SUBMODULE_CLOSED) THEN
    REWRITE_TAC[GSYM permutation_augmentation_module] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w0")
     (CONJUNCTS_THEN2 (LABEL_TAC "wc") (CONJUNCTS_THEN2 (LABEL_TAC "wi")
       (CONJUNCTS_THEN2 (LABEL_TAC "wm") (LABEL_TAC "ws"))))) THEN
    SUBGOAL_THEN
     `!y:P. y IN xs
            ==> RESTRICTION xs
                 (\x:P. ring_sub k (if x = y then ring_of_num k (CARD xs)
                                    else ring_0 k) (ring_1 k)) IN
                (w:(P->A)->bool)`
    (LABEL_TAC "dy") THENL
     [X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      USE_THEN "gtrans" (MP_TAC o SPEC `y:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `hm:K` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `RESTRICTION xs
         (\x:P. ring_sub k (if x = y then ring_of_num k (CARD xs)
                            else ring_0 k) (ring_1 k)) =
        (act:K->(P->A)->(P->A)) hm v0`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `x:P` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`G:K group`; `xs:P->bool`; `a:K->P->P`; `hm:K`; `x:P`; `z0:P`]
         GROUP_ACTION_INV_EQ) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
        USE_THEN "wg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC
     `m = ring_inv k (ring_of_num (k:A ring) (CARD(xs:P->bool)))` THEN
    SUBGOAL_THEN
     `(m:A) IN ring_carrier k /\
      ring_mul k m (ring_of_num k (CARD(xs:P->bool))) = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN SIMP_TAC[RING_INV; RING_OF_NUM] THEN
      MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:P. y IN xs
            ==> SND(product_module xs (\x:P. ring_module k))
                 (ring_mul k ((f:P->A) y) m)
                 (RESTRICTION xs
                   (\x:P. ring_sub k
                     (if x = y then ring_of_num k (CARD xs) else ring_0 k)
                     (ring_1 k))) IN (w:(P->A)->bool)`
    (LABEL_TAC "tw") THENL
     [X_GEN_TAC `y:P` THEN DISCH_TAC THEN USE_THEN "ws" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:P->A. t IN w
               ==> t IN group_carrier(FST(product_module xs
                                           (\x:P. ring_module (k:A ring))))`
    (LABEL_TAC "wcar") THENL
     [X_GEN_TAC `t:P->A` THEN DISCH_TAC THEN
      USE_THEN "augf" (MP_TAC o SPEC `t:P->A`) THEN
      ANTS_TAC THENL
       [USE_THEN "wc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:P->A) =
      group_sum (FST(product_module xs (\x:P. ring_module k))) xs
       (\y. SND(product_module xs (\x:P. ring_module k))
             (ring_mul k ((f:P->A) y) m)
             (RESTRICTION xs
               (\x:P. ring_sub k
                 (if x = y then ring_of_num k (CARD xs) else ring_0 k)
                 (ring_1 k))))`
    SUBST1_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL
       [`\z:P->A. z IN (w:(P->A)->bool)`;
        `FST(product_module xs (\x:P. ring_module (k:A ring)))`;
        `xs:P->bool`;
        `\y. SND(product_module xs (\x:P. ring_module k))
              (ring_mul k ((f:P->A) y) m)
              (RESTRICTION xs
                (\x:P. ring_sub k
                  (if x = y then ring_of_num k (CARD xs) else ring_0 k)
                  (ring_1 k)))`]
       GROUP_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "w0" ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "wm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `y:P` THEN STRIP_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]] THEN
    MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
    ASM_REWRITE_TAC[GROUP_SUM] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `xs:P->bool`; `xs:P->bool`;
      `\y. SND(product_module xs (\x:P. ring_module k))
            (ring_mul k ((f:P->A) y) m)
            (RESTRICTION xs
              (\x:P. ring_sub k
                (if x = y then ring_of_num k (CARD xs) else ring_0 k)
                (ring_1 k)))`; `x:P`]
     FREE_MODULE_GROUP_SUM_APPLY) THEN
    REWRITE_TAC[GSYM(MATCH_MP PERMUTATION_MODULE_FREE
                      (ASSUME `FINITE(xs:P->bool)`))] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      USE_THEN "wcar" MATCH_MP_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) xs
       (\y:P. ring_sub k (if y = x then (f:P->A) x else ring_0 k)
                         (ring_mul k (f y) m))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `\y:P. if y = x then (f:P->A) x else ring_0 k`;
        `\y:P. ring_mul k ((f:P->A) y) m`; `xs:P->bool`] RING_SUM_SUB) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_MUL] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_DELTA] THEN
      MP_TAC(ISPECL [`k:A ring`; `f:P->A`; `m:A`; `xs:P->bool`]
        RING_SUM_RMUL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `y:P = x` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC rl7 THEN ASM_SIMP_TAC[RING_OF_NUM];
        FIRST_ASSUM(ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC rl1 THEN ASM_SIMP_TAC[RING_MUL]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `act:K->(P->A)->(P->A)`; `act:K->(P->A)->(P->A)`; `\f:P->A. f`;
    `su:K->bool`; `\f:P->A. f(z0:P)`; `v0:P->A`]
   GROUP_MODULE_NORM_LINE_ABSOLUTELY_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[trivial_group; GROUP_MODULE_HOMOMORPHISM_ID; IMAGE_ID] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `v0:P->A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_SING];
    X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    X_GEN_TAC `w:(P->A)->bool` THEN STRIP_TAC THEN
    USE_THEN "gen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient map from the augmentation submodule onto the heart: linear,  *)
(* onto, with kernel the constants.                                          *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_HEART_QUOTIENT = prove
 (`!(xs:P->bool) (k:A ring).
        field k /\ FINITE xs /\ ~(xs = {}) /\
        ring_of_num k (CARD xs) = ring_0 k
        ==> module_homomorphism k
             (permutation_augmentation_module xs k,
              permutation_heart_module xs k)
             (right_coset (FST(permutation_augmentation_module xs k))
                          (permutation_constants xs k)) /\
            IMAGE (right_coset (FST(permutation_augmentation_module xs k))
                               (permutation_constants xs k))
                  (permutation_augmentation xs k) =
            group_carrier(FST(permutation_heart_module xs k)) /\
            (!f. f IN permutation_augmentation xs k
                 ==> (right_coset (FST(permutation_augmentation_module xs k))
                                  (permutation_constants xs k) f =
                      group_id(FST(permutation_heart_module xs k)) <=>
                      f IN permutation_constants xs k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `singleton_group T`; `xs:P->bool`; `\(gm:bool) (x:P). x`;
    `\(gm:bool) (f:P->A). RESTRICTION xs (\x. f x)`]
   PERMUTATION_HEART_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[group_action]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EXACTNESS_GEN; MODULE_EPIMORPHISM_GEN] THEN
  ASM_SIMP_TAC[PERMUTATION_AUGMENTATION_MODULE] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 3 (CONJUNCTS th); el 6 (CONJUNCTS th)] THEN
    MP_TAC(el 4 (CONJUNCTS th))) THEN
  REWRITE_TAC[group_image; group_kernel; ring_module; FST;
              RING_ADDITIVE_GROUP; GSYM SIMPLE_IMAGE] THEN
  REWRITE_TAC[GSYM permutation_constants] THEN
  ASM_SIMP_TAC[PERMUTATION_AUGMENTATION_MODULE] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The heart is absolutely irreducible when the number of points is 0 in k,  *)
(* for a group G that contains a finite set st of elements fixing two points *)
(* z0, z1 and permuting the others simply transitively, and a set su of      *)
(* elements fixing z0 and transitive on the other points. The norm of st     *)
(* maps a function f of sum 0 to (f(z0) - f(z1)) (delta_z1 - delta_z0) plus  *)
(* a constant; a function that is not constant has a translate under su with *)
(* different values at z0 and z1; the translates of delta_z1 - delta_z0      *)
(* under su are the delta_y - delta_z0, which span the functions of sum 0.   *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_HEART_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) (su:K->bool) (st:K->bool) (z0:P) (z1:P).
        field k /\ group_action G xs a /\ FINITE xs /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        z0 IN xs /\ z1 IN xs /\ ~(z1 = z0) /\
        (?y. y IN xs /\ ~(y = z0) /\ ~(y = z1)) /\
        su SUBSET group_carrier G /\
        (!s. s IN su ==> a s z0 = z0) /\
        (!y z. y IN xs /\ ~(y = z0) /\ z IN xs /\ ~(z = z0)
               ==> ?s. s IN su /\ a (group_inv G s) y = z) /\
        FINITE st /\ st SUBSET group_carrier G /\
        (!s. s IN st ==> a s z0 = z0 /\ a s z1 = z1) /\
        (!y s s'. y IN xs /\ ~(y = z0) /\ ~(y = z1) /\
                  s IN st /\ s' IN st /\
                  a (group_inv G s) y = a (group_inv G s') y
                  ==> s = s') /\
        (!y z. y IN xs /\ ~(y = z0) /\ ~(y = z1) /\
               z IN xs /\ ~(z = z0) /\ ~(z = z1)
               ==> ?s. s IN st /\ a (group_inv G s) y = z) /\
        ring_of_num k (CARD xs) = ring_0 k
        ==> absolutely_irreducible_group_module k G
              (permutation_heart_module xs k)
              (group_quotient_module_action
                (permutation_augmentation_module xs k)
                (permutation_constants xs k) act)`,
  let rla = prove
   (`!r (c:A) d n.
        c IN ring_carrier r /\ d IN ring_carrier r /\ n IN ring_carrier r /\
        ring_add r n (ring_add r (ring_1 r) (ring_1 r)) = ring_0 r
        ==> ring_mul r n c =
            ring_add r (ring_mul r (ring_sub r c d)
                                   (ring_sub r (ring_0 r) (ring_1 r)))
                       (ring_neg r (ring_add r c d))`,
    RING_TAC)
  and rlb = prove
   (`!r (c:A) d n.
        c IN ring_carrier r /\ d IN ring_carrier r /\ n IN ring_carrier r /\
        ring_add r n (ring_add r (ring_1 r) (ring_1 r)) = ring_0 r
        ==> ring_mul r n d =
            ring_add r (ring_mul r (ring_sub r c d)
                                   (ring_sub r (ring_1 r) (ring_0 r)))
                       (ring_neg r (ring_add r c d))`,
    RING_TAC)
  and rlc = prove
   (`!r (c:A) d.
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_sub r (ring_sub r (ring_0 r) c) d =
            ring_add r (ring_mul r (ring_sub r c d)
                                   (ring_sub r (ring_0 r) (ring_0 r)))
                       (ring_neg r (ring_add r c d))`,
    RING_TAC)
  and rld = prove
   (`!r (c:A) e.
        c IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_sub r c (ring_mul r c e) =
            ring_mul r c (ring_sub r (ring_1 r) e)`,
    RING_TAC)
  and rle = prove
   (`!r (c:A) e.
        c IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_sub r (ring_0 r) (ring_mul r c e) =
            ring_mul r c (ring_sub r (ring_0 r) e)`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "actf")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y2:P` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ufix")
   (CONJUNCTS_THEN2 (LABEL_TAC "utrans") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tfix")
   (CONJUNCTS_THEN2 (LABEL_TAC "tfree") (CONJUNCTS_THEN2 (LABEL_TAC "ttrans")
     (LABEL_TAC "nz0"))))))))))))))))) THEN
  SUBGOAL_THEN `~(xs:P->bool = {})` ASSUME_TAC THENL
   [UNDISCH_TAC `(z0:P) IN xs` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z0:P = z1)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(z1:P = z0)` THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 k = ring_0(k:A ring)) /\
    (!s:K. s IN su ==> s IN group_carrier G) /\
    (!s:K. s IN st ==> s IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:P->A) y.
        y IN xs /\ ~(y = z0) /\ ~(y = z1)
        ==> ring_sum k st (\s. f ((a:K->P->P) (group_inv G s) y)) =
            ring_sum k ((xs DELETE z0) DELETE z1) f /\
            CARD(st:K->bool) = CARD((xs DELETE (z0:P)) DELETE z1)`
  (LABEL_TAC "regT") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC PERMUTATION_REGULAR_SUM THEN EXISTS_TAC `xs:P->bool` THEN
    ASM_REWRITE_TAC[IN_DELETE] THEN REPEAT CONJ_TAC THENL
     [SET_TAC[];
      MAP_EVERY X_GEN_TAC [`s:K`; `x:P`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `x:P = z0` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `x:P = z1` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(((x:P) IN xs /\ ~(x = z0)) /\ ~(x = z1))` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "tfree" MATCH_MP_TAC THEN
      EXISTS_TAC `y:P` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "ttrans" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (k:A ring) (ring_of_num k (CARD(st:K->bool)))
                        (ring_add k (ring_1 k) (ring_1 k)) = ring_0 k`
  (LABEL_TAC "nst") THENL
   [USE_THEN "nz0" MP_TAC THEN
    SUBGOAL_THEN `CARD(xs:P->bool) = CARD(st:K->bool) + 1 + 1`
    SUBST1_TAC THENL
     [USE_THEN "regT" (MP_TAC o SPECL [`\x:P. ring_0 (k:A ring)`; `y2:P`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      SUBGOAL_THEN
       `xs = (z0:P) INSERT z1 INSERT ((xs DELETE z0) DELETE z1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL
       [MAP_EVERY UNDISCH_TAC [`(z0:P) IN xs`; `(z1:P) IN xs`] THEN
        SET_TAC[];
        ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_DELETE; IN_INSERT;
                     IN_DELETE] THEN
        ARITH_TAC];
      REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] PERMUTATION_HEART_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [1;2;7]) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`] PERMUTATION_HEART_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pim") (LABEL_TAC "pker"))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`] PERMUTATION_HEART_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_SUBMODULE_PERMUTATION_AUGMENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "augact" o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `module k (permutation_augmentation_module (xs:P->bool) (k:A ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->A. f IN permutation_augmentation xs k
             ==> f IN group_carrier(FST(product_module xs
                                         (\x:P. ring_module k))) /\
                 (!x. x IN xs ==> f x IN ring_carrier k) /\
                 ring_sum k xs f = ring_0 k`
  (LABEL_TAC "augf") THENL
   [REWRITE_TAC[IN_PERMUTATION_AUGMENTATION; PERMUTATION_MODULE_CARRIER] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_CONSTANTS_SUBSET_AUGMENTATION) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "csub") THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "plin") o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  FIRST_ASSUM(LABEL_TAC "pmul" o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  SUBGOAL_THEN
   `!f:P->A. f IN permutation_augmentation xs k
             ==> right_coset (FST(permutation_augmentation_module xs k))
                             (permutation_constants xs k) f IN
                 group_carrier(FST(permutation_heart_module xs k))`
  (LABEL_TAC "pcar") THENL
   [X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "pim" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `FST(permutation_heart_module (xs:P->bool) (k:A ring))`;
    `SND(permutation_heart_module (xs:P->bool) (k:A ring))`]
   MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC "hmsm") THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `FST(permutation_augmentation_module (xs:P->bool) (k:A ring))`;
    `SND(permutation_augmentation_module (xs:P->bool) (k:A ring))`]
   MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC "amsm") THEN
  ABBREV_TAC
   `v1 = RESTRICTION xs
          (\x:P. ring_sub (k:A ring)
                   (if x = z1 then ring_1 k else ring_0 k)
                   (if x = z0 then ring_1 k else ring_0 k))` THEN
  SUBGOAL_THEN
   `!x:P. x IN xs
          ==> (v1:P->A) x =
              ring_sub k (if x = z1 then ring_1 k else ring_0 k)
                         (if x = z0 then ring_1 k else ring_0 k)`
  (LABEL_TAC "v1v") THENL
   [EXPAND_TAC "v1" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `(v1:P->A) IN permutation_augmentation xs k`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_PERMUTATION_AUGMENTATION] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "v1" THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_1; RING_0];
      TRANS_TAC EQ_TRANS
       `ring_sum (k:A ring) xs
         (\x:P. ring_sub k (if x = z1 then ring_1 k else ring_0 k)
                           (if x = z0 then ring_1 k else ring_0 k))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `\x:P. if x = z1 then ring_1 k else ring_0 (k:A ring)`;
        `\x:P. if x = z0 then ring_1 k else ring_0 (k:A ring)`;
        `xs:P->bool`] RING_SUM_SUB) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[RING_1; RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_1; RING_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v1:P->A) IN permutation_constants xs k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[permutation_constants; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(C AP_THM `z1:P` th) THEN MP_TAC(C AP_THM `y2:P` th)) THEN
    ASM_SIMP_TAC[RESTRICTION; RING_SUB_RZERO; RING_0; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:P. x IN xs ==> (v1:P->A) x IN ring_carrier k`
  (LABEL_TAC "v1k") THENL
   [USE_THEN "augf" (MP_TAC o SPEC `v1:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->A.
        f IN permutation_augmentation xs k
        ==> group_sum (FST(permutation_augmentation_module xs k)) st
                      (\gm. (act:K->(P->A)->(P->A)) gm f) =
            RESTRICTION xs
             (\x. ring_add k
                   (ring_mul k (ring_sub k (f z0) (f z1)) ((v1:P->A) x))
                   (ring_neg k (ring_add k (f z0) (f z1))))`
  (LABEL_TAC "normT") THENL
   [X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[permutation_augmentation_module; FST] THEN
    MP_TAC(ISPECL
     [`FST(product_module xs (\x:P. ring_module (k:A ring)))`;
      `permutation_augmentation (xs:P->bool) (k:A ring)`; `st:K->bool`;
      `\gm:K. (act:K->(P->A)->(P->A)) gm f`]
     GROUP_SUM_SUBGROUP_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      USE_THEN "augact" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(f:P->A) z0 IN ring_carrier k /\ f z1 IN ring_carrier k /\
      ring_of_num k (CARD(st:K->bool)) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
    MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
    REWRITE_TAC[GROUP_SUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUB];
        MATCH_MP_TAC RING_NEG THEN ASM_SIMP_TAC[RING_ADD]];
      ALL_TAC] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
      `act:K->(P->A)->(P->A)`; `st:K->bool`; `f:P->A`; `x:P`]
     PERMUTATION_NORM_APPLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_CASES_TAC `x:P = z0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`; `st:K->bool`;
        `f:P->A`; `z0:P`] PERMUTATION_FIXED_SUM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC rla THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `x:P = z1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`; `st:K->bool`;
        `f:P->A`; `z1:P`] PERMUTATION_FIXED_SUM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC rlb THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "regT" (MP_TAC o SPECL [`f:P->A`; `x:P`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:P->A`; `xs DELETE (z0:P)`; `z1:P`]
      RING_SUM_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:P->A`; `xs:P->bool`; `z0:P`]
      RING_SUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC rlc THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->A.
        f IN permutation_augmentation xs k
        ==> right_coset (FST(permutation_augmentation_module xs k))
                        (permutation_constants xs k)
             (group_sum (FST(permutation_augmentation_module xs k)) st
                        (\gm. (act:K->(P->A)->(P->A)) gm f)) =
            SND(permutation_heart_module xs k)
               (ring_sub k (f z0) (f z1))
               (right_coset (FST(permutation_augmentation_module xs k))
                            (permutation_constants xs k) (v1:P->A))`
  (LABEL_TAC "normH") THENL
   [X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "normT" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k ((f:P->A) z0) (f z1) IN ring_carrier k /\
      ring_neg k (ring_add k (f z0) (f z1)) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_NEG; RING_ADD]; ALL_TAC] THEN
    ABBREV_TAC `c:A = ring_sub k ((f:P->A) z0) (f z1)` THEN
    ABBREV_TAC `d:A = ring_neg k (ring_add k ((f:P->A) z0) (f z1))` THEN
    SUBGOAL_THEN
     `RESTRICTION xs (\x:P. ring_add k (ring_mul k c ((v1:P->A) x)) d) =
      group_mul (FST(permutation_augmentation_module xs k))
       (SND(permutation_augmentation_module xs k) c v1)
       (RESTRICTION xs (\x:P. d))`
    SUBST1_TAC THENL
     [REWRITE_TAC[MATCH_MP PERMUTATION_AUGMENTATION_MODULE
                   (ASSUME `FINITE(xs:P->bool)`)] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(permutation_augmentation_module xs k) c (v1:P->A) IN
      permutation_augmentation xs k /\
      RESTRICTION xs (\x:P. d:A) IN permutation_constants xs k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "amsm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[permutation_constants; IN_ELIM_THM] THEN
        EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION xs (\x:P. d:A) IN permutation_augmentation xs k`
    ASSUME_TAC THENL
     [USE_THEN "csub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "pmul" (MP_TAC o SPECL
     [`SND(permutation_augmentation_module xs k) c (v1:P->A)`;
      `RESTRICTION xs (\x:P. d:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "plin" (MP_TAC o SPECL [`c:A`; `v1:P->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pker" (MP_TAC o SPEC `RESTRICTION xs (\x:P. d:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN USE_THEN "hmsm" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "pcar" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->A.
        f IN permutation_augmentation xs k /\
        ~(f IN permutation_constants xs k)
        ==> ?gm. gm IN group_carrier G /\
                 ~(ring_sub k ((act:K->(P->A)->(P->A)) gm f z0)
                              (act gm f z1) = ring_0 k)`
  (LABEL_TAC "det") THENL
   [X_GEN_TAC `f:P->A` THEN STRIP_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `?y:P. y IN xs /\ ~((f:P->A) y = f z0)`
    STRIP_ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
      PURE_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
      DISCH_THEN(fun th ->
        UNDISCH_TAC `~((f:P->A) IN permutation_constants xs k)` THEN
        REWRITE_TAC[permutation_constants; IN_ELIM_THM] THEN
        EXISTS_TAC `(f:P->A) z0` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
        MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                      REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
          ASM_SIMP_TAC[RESTRICTION];
          SIMP_TAC[RESTRICTION] THEN ACCEPT_TAC th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y:P = z0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((f:P->A) z0 = f z0)` THEN REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "utrans" (MP_TAC o SPECL [`z1:P`; `y:P`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:K` THEN
    SUBGOAL_THEN `(s:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:K group`; `xs:P->bool`; `a:K->P->P`; `s:K`; `z0:P`; `z0:P`]
     GROUP_ACTION_INV_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ufix" (fun th -> ASM_SIMP_TAC[th]) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. group_submodule k G (permutation_augmentation_module xs k)
                        (act:K->(P->A)->(P->A)) w /\
        (v1:P->A) IN w
        ==> w = permutation_augmentation xs k`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `w:(P->A)->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wg") o
      GEN_REWRITE_RULE I [group_submodule]) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `subgroup_generated (FST(product_module xs (\x:P. ring_module k)))
                          (permutation_augmentation xs (k:A ring))`;
      `SND(product_module xs (\x:P. ring_module (k:A ring)))`;
      `w:(P->A)->bool`] SUBMODULE_CLOSED) THEN
    REWRITE_TAC[GSYM permutation_augmentation_module] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w0")
     (CONJUNCTS_THEN2 (LABEL_TAC "wc") (CONJUNCTS_THEN2 (LABEL_TAC "wi")
       (CONJUNCTS_THEN2 (LABEL_TAC "wm") (LABEL_TAC "ws"))))) THEN
    SUBGOAL_THEN
     `!y:P. y IN xs
            ==> RESTRICTION xs
                 (\x:P. ring_sub k (if x = y then ring_1 k else ring_0 k)
                                   (if x = z0 then ring_1 k else ring_0 k))
                IN (w:(P->A)->bool)`
    (LABEL_TAC "dy") THENL
     [X_GEN_TAC `y:P` THEN DISCH_TAC THEN ASM_CASES_TAC `y:P = z0` THENL
       [SUBGOAL_THEN
         `RESTRICTION xs
           (\x:P. ring_sub k (if x = y then ring_1 k else ring_0 k)
                             (if x = z0 then ring_1 k else ring_0 k)) =
          group_id(FST(product_module xs (\x:P. ring_module (k:A ring))))`
        SUBST1_TAC THENL
         [ASM_REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS;
                          RESTRICTION_EXTENSION] THEN
          GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
          COND_CASES_TAC THEN REWRITE_TAC[RING_1; RING_0];
          USE_THEN "w0" ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "utrans" (MP_TAC o SPECL [`y:P`; `z1:P`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:K` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(s:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(a:K->P->P) s z1 = y /\ a s z0 = z0`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
        MP_TAC(ISPECL
         [`G:K group`; `xs:P->bool`; `a:K->P->P`; `s:K`; `y:P`; `z1:P`]
         GROUP_ACTION_INV_EQ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `RESTRICTION xs
         (\x:P. ring_sub k (if x = y then ring_1 k else ring_0 k)
                           (if x = z0 then ring_1 k else ring_0 k)) =
        (act:K->(P->A)->(P->A)) s v1`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `x:P` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`G:K group`; `xs:P->bool`; `a:K->P->P`; `s:K`; `x:P`; `z0:P`]
         GROUP_ACTION_INV_EQ) THEN
        MP_TAC(ISPECL
         [`G:K group`; `xs:P->bool`; `a:K->P->P`; `s:K`; `x:P`; `z1:P`]
         GROUP_ACTION_INV_EQ) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[];
        USE_THEN "wg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!y:P. y IN xs
            ==> SND(product_module xs (\x:P. ring_module k))
                 ((f:P->A) y)
                 (RESTRICTION xs
                   (\x:P. ring_sub k
                     (if x = y then ring_1 k else ring_0 k)
                     (if x = z0 then ring_1 k else ring_0 k))) IN
                (w:(P->A)->bool)`
    (LABEL_TAC "tw") THENL
     [X_GEN_TAC `y:P` THEN DISCH_TAC THEN USE_THEN "ws" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:P->A. t IN w
               ==> t IN group_carrier(FST(product_module xs
                                           (\x:P. ring_module (k:A ring))))`
    (LABEL_TAC "wcar") THENL
     [X_GEN_TAC `t:P->A` THEN DISCH_TAC THEN
      USE_THEN "augf" (MP_TAC o SPEC `t:P->A`) THEN
      ANTS_TAC THENL
       [USE_THEN "wc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:P->A) =
      group_sum (FST(product_module xs (\x:P. ring_module k))) xs
       (\y. SND(product_module xs (\x:P. ring_module k))
             ((f:P->A) y)
             (RESTRICTION xs
               (\x:P. ring_sub k
                 (if x = y then ring_1 k else ring_0 k)
                 (if x = z0 then ring_1 k else ring_0 k))))`
    SUBST1_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL
       [`\z:P->A. z IN (w:(P->A)->bool)`;
        `FST(product_module xs (\x:P. ring_module (k:A ring)))`;
        `xs:P->bool`;
        `\y. SND(product_module xs (\x:P. ring_module k))
              ((f:P->A) y)
              (RESTRICTION xs
                (\x:P. ring_sub k
                  (if x = y then ring_1 k else ring_0 k)
                  (if x = z0 then ring_1 k else ring_0 k)))`]
       GROUP_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "w0" ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "wm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `y:P` THEN STRIP_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]] THEN
    MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
    ASM_REWRITE_TAC[GROUP_SUM] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `xs:P->bool`; `xs:P->bool`;
      `\y. SND(product_module xs (\x:P. ring_module k))
            ((f:P->A) y)
            (RESTRICTION xs
              (\x:P. ring_sub k
                (if x = y then ring_1 k else ring_0 k)
                (if x = z0 then ring_1 k else ring_0 k)))`; `x:P`]
     FREE_MODULE_GROUP_SUM_APPLY) THEN
    REWRITE_TAC[GSYM(MATCH_MP PERMUTATION_MODULE_FREE
                      (ASSUME `FINITE(xs:P->bool)`))] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      USE_THEN "wcar" MATCH_MP_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(if x:P = z0 then ring_1 k else ring_0 (k:A ring)) IN ring_carrier k`
    ASSUME_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[RING_1; RING_0]; ALL_TAC] THEN
    ABBREV_TAC `c0:A = if x:P = z0 then ring_1 k else ring_0 k` THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) xs
       (\y:P. ring_sub k (if y = x then (f:P->A) x else ring_0 k)
                         (ring_mul k (f y) c0))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `\y:P. if y = x then (f:P->A) x else ring_0 k`;
        `\y:P. ring_mul k ((f:P->A) y) c0`; `xs:P->bool`] RING_SUM_SUB) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_MUL] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_DELTA] THEN
      MP_TAC(ISPECL [`k:A ring`; `f:P->A`; `c0:A`; `xs:P->bool`]
        RING_SUM_RMUL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `y:P = x` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC rld THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC rle THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~trivial_group(FST(permutation_heart_module (xs:P->bool) (k:A ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC
     `right_coset (FST(permutation_augmentation_module xs k))
                  (permutation_constants xs k) (v1:P->A)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `permutation_augmentation_module (xs:P->bool) (k:A ring)`;
    `permutation_heart_module (xs:P->bool) (k:A ring)`;
    `act:K->(P->A)->(P->A)`;
    `group_quotient_module_action
      (permutation_augmentation_module xs k)
      (permutation_constants xs k) (act:K->(P->A)->(P->A))`;
    `right_coset (FST(permutation_augmentation_module (xs:P->bool)
                                                      (k:A ring)))
                 (permutation_constants xs k)`;
    `st:K->bool`; `\f:P->A. ring_sub k (f(z0:P)) (f z1)`; `v1:P->A`]
   GROUP_MODULE_NORM_LINE_ABSOLUTELY_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "augf" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[RING_SUB]];
    X_GEN_TAC `f:P->A` THEN STRIP_TAC THEN
    USE_THEN "det" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pker" (MP_TAC o SPEC `f:P->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:(P->A)->bool` THEN STRIP_TAC THEN
    USE_THEN "gen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Functions that are invariant modulo the constants. If su fixes z0 and is  *)
(* transitive on the other points, and every translate of f under su         *)
(* differs from f by a constant, then f is invariant under su and constant   *)
(* off z0. Hence the heart has no nonzero vector fixed by su.                *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_INVARIANT_MODULO_CONSTANTS = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) (su:K->bool) (z0:P) (f:P->A).
        group_action G xs a /\
        (!gm h. gm IN group_carrier G
                ==> act gm h =
                    RESTRICTION xs (\x. h (a (group_inv G gm) x))) /\
        z0 IN xs /\ su SUBSET group_carrier G /\
        (!s. s IN su ==> a s z0 = z0) /\
        (!y z. y IN xs /\ ~(y = z0) /\ z IN xs /\ ~(z = z0)
               ==> ?s. s IN su /\ a (group_inv G s) y = z) /\
        (!x. x IN xs ==> f x IN ring_carrier k) /\
        (!s. s IN su
             ==> ?c. c IN ring_carrier k /\
                     !x. x IN xs ==> act s f x = ring_add k (f x) c)
        ==> (!s x. s IN su /\ x IN xs ==> act s f x = f x) /\
            (!y z. y IN xs /\ ~(y = z0) /\ z IN xs /\ ~(z = z0)
                   ==> f y = f z)`,
  let rl = prove
   (`!r (x:A) c.
        x IN ring_carrier r /\ c IN ring_carrier r /\ x = ring_add r x c
        ==> c = ring_0 r`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "actf")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "usub" o GEN_REWRITE_RULE I [SUBSET])
   (CONJUNCTS_THEN2 (LABEL_TAC "ufix") (CONJUNCTS_THEN2 (LABEL_TAC "utrans")
   (CONJUNCTS_THEN2 (LABEL_TAC "fk") (LABEL_TAC "shift")))))))) THEN
  SUBGOAL_THEN
   `!s x. s IN su /\ x IN xs
          ==> (act:K->(P->A)->(P->A)) s f x = f x`
  (LABEL_TAC "inv") THENL
   [MAP_EVERY X_GEN_TAC [`s:K`; `x:P`] THEN STRIP_TAC THEN
    USE_THEN "shift" (MP_TAC o SPEC `s:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "sh"))) THEN
    SUBGOAL_THEN `c:A = ring_0 k` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC rl THEN EXISTS_TAC `(f:P->A) z0` THEN
      ASM_SIMP_TAC[] THEN
      REMOVE_THEN "sh" (MP_TAC o SPEC `z0:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`G:K group`; `xs:P->bool`; `a:K->P->P`; `s:K`; `z0:P`; `z0:P`]
       GROUP_ACTION_INV_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "ufix" (fun th -> ASM_SIMP_TAC[th]) THEN STRIP_TAC THEN
      USE_THEN "actf" (fun th -> ASM_SIMP_TAC[th; RESTRICTION]);
      USE_THEN "sh" (fun th -> ASM_SIMP_TAC[th; RING_ADD_RZERO])];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`y:P`; `z:P`] THEN STRIP_TAC THEN
  USE_THEN "utrans" (MP_TAC o SPECL [`y:P`; `z:P`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:K` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "inv" (MP_TAC o SPECL [`s:K`; `y:P`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "actf" (fun th -> ASM_SIMP_TAC[th; RESTRICTION]));;

let PERMUTATION_HEART_NO_FIXED_VECTOR = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) (su:K->bool) (z0:P).
        field k /\ group_action G xs a /\ FINITE xs /\
        (!gm h. gm IN group_carrier G
                ==> act gm h =
                    RESTRICTION xs (\x. h (a (group_inv G gm) x))) /\
        z0 IN xs /\ (?y. y IN xs /\ ~(y = z0)) /\
        su SUBSET group_carrier G /\
        (!s. s IN su ==> a s z0 = z0) /\
        (!y z. y IN xs /\ ~(y = z0) /\ z IN xs /\ ~(z = z0)
               ==> ?s. s IN su /\ a (group_inv G s) y = z) /\
        ring_of_num k (CARD xs) = ring_0 k
        ==> !v. v IN group_carrier(FST(permutation_heart_module xs k)) /\
                (!s. s IN su
                     ==> group_quotient_module_action
                          (permutation_augmentation_module xs k)
                          (permutation_constants xs k) act s v = v)
                ==> v = group_id(FST(permutation_heart_module xs k))`,
  let rl1 = prove
   (`!r (x:A) y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r x (ring_sub r y x) = y`,
    RING_TAC)
  and rl2 = prove
   (`!r (x:A) y c.
        x IN ring_carrier r /\ y IN ring_carrier r /\ c IN ring_carrier r /\
        ring_sub r y x = c
        ==> y = ring_add r x c`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "actf")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y0:P` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ufix")
   (CONJUNCTS_THEN2 (LABEL_TAC "utrans") (LABEL_TAC "nz0")))))))))) THEN
  SUBGOAL_THEN `~(xs:P->bool = {})` ASSUME_TAC THENL
   [UNDISCH_TAC `(z0:P) IN xs` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!s:K. s IN su ==> s IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`] PERMUTATION_HEART_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "hequi" (CONJUNCT2(GEN_REWRITE_RULE I
      [group_module_homomorphism] (el 7 (CONJUNCTS th))))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`] PERMUTATION_HEART_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pim") (LABEL_TAC "pker"))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
    PERMUTATION_AUGMENTATION_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ammul") (K ALL_TAC)))) THEN
  FIRST_ASSUM(LABEL_TAC "pmul" o MATCH_MP GROUP_HOMOMORPHISM_MUL o
    CONJUNCT1 o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `!f:P->A. f IN permutation_augmentation xs k
             ==> right_coset (FST(permutation_augmentation_module xs k))
                             (permutation_constants xs k) f IN
                 group_carrier(FST(permutation_heart_module xs k))`
  (LABEL_TAC "pcar") THENL
   [X_GEN_TAC `f:P->A` THEN DISCH_TAC THEN
    USE_THEN "pim" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm f. gm IN group_carrier G /\ f IN permutation_augmentation xs k
           ==> (act:K->(P->A)->(P->A)) gm f IN
               permutation_augmentation xs k`
  (LABEL_TAC "amclo") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:(P->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "vfix")) THEN
  USE_THEN "pim" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:P->A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  USE_THEN "pker" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`; `f:P->A`]
    IN_PERMUTATION_AUGMENTATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN su
        ==> ?c. c IN ring_carrier k /\
                !x. x IN xs
                    ==> (act:K->(P->A)->(P->A)) s f x = ring_add k (f x) c`
  (LABEL_TAC "shift") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act:K->(P->A)->(P->A)) s f IN permutation_augmentation xs k`
    ASSUME_TAC THENL
     [USE_THEN "amclo" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `h = (act:K->(P->A)->(P->A)) s f` THEN
    MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`; `h:P->A`]
      IN_PERMUTATION_AUGMENTATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC
     `d = RESTRICTION xs (\x:P. ring_sub k ((h:P->A) x) (f x))` THEN
    SUBGOAL_THEN `(d:P->A) IN permutation_augmentation xs k`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_PERMUTATION_AUGMENTATION] THEN EXPAND_TAC "d" THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k xs (\x:P. ring_sub k ((h:P->A) x) (f x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_SUB; RING_SUB_REFL; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:P->A) =
      group_mul (FST(permutation_augmentation_module xs k)) f d`
    ASSUME_TAC THENL
     [USE_THEN "ammul" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
      MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
      REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN SIMP_TAC[RESTRICTION] THEN
      CONJ_TAC THEN X_GEN_TAC `x:P` THEN DISCH_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[RING_SUB];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC rl1 THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:P->A) IN permutation_constants xs k` MP_TAC THENL
     [USE_THEN "pker" (MP_TAC o SPEC `d:P->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`FST(permutation_heart_module (xs:P->bool) (k:A ring))`;
        `right_coset (FST(permutation_augmentation_module xs k))
                     (permutation_constants xs k) (f:P->A)`;
        `right_coset (FST(permutation_augmentation_module xs k))
                     (permutation_constants xs k) (d:P->A)`]
       GROUP_RID_EQ) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN USE_THEN "pcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "pmul" (MP_TAC o SPECL [`f:P->A`; `d:P->A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      UNDISCH_THEN
       `(h:P->A) =
        group_mul (FST(permutation_augmentation_module xs k)) f d`
       (SUBST1_TAC o SYM) THEN
      EXPAND_TAC "h" THEN
      USE_THEN "hequi" (MP_TAC o SPECL [`s:K`; `f:P->A`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "vfix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_THEN
     `(h:P->A) =
      group_mul (FST(permutation_augmentation_module xs k)) f d`
     (K ALL_TAC) THEN
    REWRITE_TAC[permutation_constants; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    DISCH_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN MATCH_MP_TAC rl2 THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
    `act:K->(P->A)->(P->A)`; `su:K->bool`; `z0:P`; `f:P->A`]
   PERMUTATION_INVARIANT_MODULO_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "off" o CONJUNCT2) THEN
  REMOVE_THEN "shift" (K ALL_TAC) THEN
  SUBGOAL_THEN `(f:P->A) z0 = f y0` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `f:P->A`; `\x:P. (f:P->A) y0`; `xs:P->bool`]
     RING_SUM_SUB) THEN
    ASM_SIMP_TAC[RING_SUM_CONST; RING_MUL_LZERO; RING_SUB_REFL; RING_0] THEN
    SUBGOAL_THEN
     `ring_sum k xs (\x:P. ring_sub k ((f:P->A) x) (f y0)) =
      ring_sum k xs
       (\x. if x = z0 then ring_sub k (f z0) (f y0) else ring_0 k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "off" (MP_TAC o SPECL [`x:P`; `y0:P`]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL];
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_SUB; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  REWRITE_TAC[permutation_constants; IN_ELIM_THM] THEN
  EXISTS_TAC `(f:P->A) y0` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
  REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:P = z0` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The projective line over a field in coordinates. A line of the plane is   *)
(* the line of a vector (x,y), written lambda i. if i = 1 then x else y;     *)
(* two such lines agree iff x y' = x' y; a matrix acts on the coordinates.   *)
(* ========================================================================= *)

let VEC2_COMPONENT = prove
 (`!(x:A) y. ((lambda i. if i = 1 then x else y):A^2)$1 = x /\
             ((lambda i. if i = 1 then x else y):A^2)$2 = y`,
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let VEC2_EQ_0 = prove
 (`!(f:A ring) x y.
        (lambda i. if i = 1 then x else y):A^2 = (lambda i. ring_0 f) <=>
        x = ring_0 f /\ y = ring_0 f`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH]);;

let EXISTS_VEC2 = prove
 (`!P. (?v:A^2. P v) <=>
       (?x y. P((lambda i. if i = 1 then x else y):A^2))`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `v:A^2`) THEN
    MAP_EVERY EXISTS_TAC [`(v:A^2)$1`; `(v:A^2)$2`] THEN
    SUBGOAL_THEN `(lambda i. if i = 1 then (v:A^2)$1 else v$2):A^2 = v`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH];
    MESON_TAC[]]);;

let RING_VECTOR_VEC2 = prove
 (`!(f:A ring) x y.
        ring_vector f ((lambda i. if i = 1 then x else y):A^2) <=>
        x IN ring_carrier f /\ y IN ring_carrier f`,
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2; VEC2_COMPONENT]);;

let IN_RING_LINES_2 = prove
 (`!(f:A ring) (l:A^2->bool).
        l IN ring_lines f <=>
        ?x y. x IN ring_carrier f /\ y IN ring_carrier f /\
              ~(x = ring_0 f /\ y = ring_0 f) /\
              l = ring_vector_line f (lambda i. if i = 1 then x else y)`,
  REWRITE_TAC[ring_lines; IN_ELIM_THM; EXISTS_VEC2; RING_VECTOR_VEC2;
              VEC2_EQ_0; GSYM CONJ_ASSOC]);;

let IMAGE_RING_MAT2_VECTOR_LINE = prove
 (`!(f:A ring) a b c d x y.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> IMAGE (ring_matrix_vector_mul f (ring_mat2 a b c d))
                  (ring_vector_line f (lambda i. if i = 1 then x else y)) =
            ring_vector_line f
             (lambda i. if i = 1
                        then ring_add f (ring_mul f a x) (ring_mul f b y)
                        else ring_add f (ring_mul f c x) (ring_mul f d y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE; RING_MATRIX_MAT2; RING_VECTOR_VEC2;
               RING_MATRIX_VECTOR_MUL_MAT2; VEC2_COMPONENT]);;

let RING_VECTOR_LINE_2_EQ = prove
 (`!(f:A ring) x y x' y'.
        field f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        x' IN ring_carrier f /\ y' IN ring_carrier f /\
        ~(x = ring_0 f /\ y = ring_0 f) /\
        ~(x' = ring_0 f /\ y' = ring_0 f)
        ==> (ring_vector_line f ((lambda i. if i = 1 then x else y):A^2) =
             ring_vector_line f (lambda i. if i = 1 then x' else y') <=>
             ring_mul f x y' = ring_mul f x' y)`,
  let lemma1 = prove
   (`!f (c:A) x y.
        c IN ring_carrier f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> ring_mul f x (ring_mul f c y) = ring_mul f (ring_mul f c x) y`,
    RING_TAC)
  and lemma2 = prove
   (`!(f:A ring) x y x' y'.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        x' IN ring_carrier f /\ y' IN ring_carrier f /\
        ~(x = ring_0 f) /\ ~(x' = ring_0 f /\ y' = ring_0 f) /\
        ring_mul f x y' = ring_mul f x' y
        ==> ~(ring_div f x' x = ring_0 f) /\
            x' = ring_mul f (ring_div f x' x) x /\
            y' = ring_mul f (ring_div f x' x) y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lemma3 = prove
   (`!(f:A ring) y x' y'.
        field f /\ y IN ring_carrier f /\
        x' IN ring_carrier f /\ y' IN ring_carrier f /\
        ~(y = ring_0 f) /\ ~(x' = ring_0 f /\ y' = ring_0 f) /\
        ring_mul f (ring_0 f) y' = ring_mul f x' y
        ==> ~(ring_div f y' y = ring_0 f) /\
            x' = ring_mul f (ring_div f y' y) (ring_0 f) /\
            y' = ring_mul f (ring_div f y' y) y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN FIELD_TAC) in
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `(lambda i. if i = 1 then x' else y'):A^2`]
     RING_VECTOR_LINE_SELF) THEN
    ASM_REWRITE_TAC[RING_VECTOR_VEC2] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE; VEC2_COMPONENT] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `?c:A. ring_unit f c /\ x' = ring_mul f c x /\ y' = ring_mul f c y`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN ASM_CASES_TAC `x:A = ring_0 f` THENL
       [EXISTS_TAC `ring_div f y' (y:A)` THEN
        ASM_SIMP_TAC[RING_DIV; GSYM CONJ_ASSOC] THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC lemma3 THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        EXISTS_TAC `ring_div f x' (x:A)` THEN
        ASM_SIMP_TAC[RING_DIV; GSYM CONJ_ASSOC] THEN
        MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`f:A ring`; `c:A`; `(lambda i. if i = 1 then x else y):A^2`]
       RING_VECTOR_LINE_UNIT_MUL) THEN
      ASM_REWRITE_TAC[RING_VECTOR_VEC2; VEC2_COMPONENT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH]]]);;

let RING_LINES_2_CASES = prove
 (`!(f:A ring) (l:A^2->bool).
        field f
        ==> (l IN ring_lines f <=>
             l = ring_vector_line f (ring_vector_basis f 1) \/
             ?z. z IN ring_carrier f /\
                 l = ring_vector_line f
                       (lambda i. if i = 1 then z else ring_1 f))`,
  let lemma = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_mul f x (ring_1 f) = ring_mul f (ring_div f x y) y`,
    FIELD_TAC) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_vector_basis] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  REWRITE_TAC[IN_RING_LINES_2] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
    ASM_CASES_TAC `y:A = ring_0 f` THENL
     [DISJ1_TAC THEN
      SUBGOAL_THEN `~(x:A = ring_0 f)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_THEN `y:A = ring_0 f` SUBST_ALL_TAC THEN
      MP_TAC(ISPECL
       [`f:A ring`; `x:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`]
       RING_VECTOR_LINE_2_EQ) THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO];
      DISJ2_TAC THEN EXISTS_TAC `ring_div f x (y:A)` THEN
      ASM_SIMP_TAC[RING_DIV] THEN
      MP_TAC(ISPECL
       [`f:A ring`; `x:A`; `y:A`; `ring_div f x (y:A)`; `ring_1 f:A`]
       RING_VECTOR_LINE_2_EQ) THEN
      ASM_SIMP_TAC[RING_DIV; RING_1; lemma]];
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_1 f:A`; `ring_0 f:A`] THEN
      ASM_REWRITE_TAC[RING_0; RING_1];
      MAP_EVERY EXISTS_TAC [`z:A`; `ring_1 f:A`] THEN
      ASM_REWRITE_TAC[RING_1]]]);;

let RING_VECTOR_LINE_2_DISTINCT = prove
 (`!(f:A ring).
        field f
        ==> (!z. z IN ring_carrier f
                 ==> ~(ring_vector_line f
                         ((lambda i. if i = 1 then z else ring_1 f):A^2) =
                       ring_vector_line f (ring_vector_basis f 1))) /\
            (!z w. z IN ring_carrier f /\ w IN ring_carrier f
                   ==> (ring_vector_line f
                          ((lambda i. if i = 1 then z else ring_1 f):A^2) =
                        ring_vector_line f
                          (lambda i. if i = 1 then w else ring_1 f) <=>
                        z = w))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o GSYM o MATCH_MP FIELD_NONTRIVIAL) THEN
  REWRITE_TAC[ring_vector_basis] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_2_EQ; RING_0; RING_1; RING_MUL_RZERO;
               RING_MUL_LID; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The matrices (a b; 0 1): product, inverse, and action on the line of      *)
(* (1,0) (the point at infinity) and on the lines of the vectors (z,1).      *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_MAT2_AFFINE = prove
 (`!(f:A ring) a b a' b'.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        a' IN ring_carrier f /\ b' IN ring_carrier f
        ==> ring_matrix_mul f (ring_mat2 a b (ring_0 f) (ring_1 f))
                              (ring_mat2 a' b' (ring_0 f) (ring_1 f)) =
            ring_mat2 (ring_mul f a a') (ring_add f (ring_mul f a b') b)
                      (ring_0 f) (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID;
               RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL; RING_0; RING_1]);;

let RING_MATRIX_INV_MAT2_AFFINE = prove
 (`!(f:A ring) a b.
        ring_unit f a /\ b IN ring_carrier f
        ==> ring_matrix_inv f (ring_mat2 a b (ring_0 f) (ring_1 f)) =
            ring_mat2 (ring_inv f a)
                      (ring_neg f (ring_mul f (ring_inv f a) b))
                      (ring_0 f) (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_SUB_RZERO; RING_NEG_0;
               RING_MUL_LINV; RING_MUL_RNEG; RING_INV; RING_0; RING_1]);;

let IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE = prove
 (`!(f:A ring) a b.
        ring_mat2 a b (ring_0 f) (ring_1 f) IN
        group_carrier(general_linear_group f) <=>
        ring_unit f a /\ b IN ring_carrier f`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1]);;

let RING_MAT2_AFFINE_ACTION = prove
 (`!(f:A ring) a b.
        field f /\ ring_unit f a /\ b IN ring_carrier f
        ==> IMAGE (ring_matrix_vector_mul f
                    (ring_mat2 a b (ring_0 f) (ring_1 f)))
                  (ring_vector_line f (ring_vector_basis f 1)) =
            ring_vector_line f (ring_vector_basis f 1) /\
            !z. z IN ring_carrier f
                ==> IMAGE (ring_matrix_vector_mul f
                            (ring_mat2 a b (ring_0 f) (ring_1 f)))
                          (ring_vector_line f
                            (lambda i. if i = 1 then z else ring_1 f)) =
                    ring_vector_line f
                     (lambda i. if i = 1
                                then ring_add f (ring_mul f a z) b
                                else ring_1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [MATCH_MP FIELD_UNIT (ASSUME `field(f:A ring)`)]) THEN
  REWRITE_TAC[ring_vector_basis] THEN
  ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID;
               RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_2_EQ; RING_0; RING_1; RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent matrices (1 t; 0 1) fix the point at infinity and permute   *)
(* the other points simply transitively; the diagonal matrices (c 0; 0 1)    *)
(* fix infinity and the line of (0,1) and permute the rest simply            *)
(* transitively (in the form with inverses that the norm arguments use).     *)
(* ------------------------------------------------------------------------- *)

let RING_LINES_2_UNIPOTENT_REGULAR = prove
 (`!(f:A ring).
        field f
        ==> (!y s s'.
                y IN ring_lines f /\
                ~(y = ring_vector_line f (ring_vector_basis f 1)) /\
                s IN {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
                      t IN ring_carrier f} /\
                s' IN {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
                       t IN ring_carrier f} /\
                IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s)) y =
                IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s')) y
                ==> s = s') /\
            (!y z. y IN ring_lines f /\
                   ~(y = ring_vector_line f (ring_vector_basis f 1)) /\
                   z IN ring_lines f /\
                   ~(z = ring_vector_line f (ring_vector_basis f 1))
                   ==> ?s. s IN {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) |
                                 t | t IN ring_carrier f} /\
                           IMAGE (ring_matrix_vector_mul f
                                   (ring_matrix_inv f s)) y = z)`,
  let lemma1 = prove
   (`!f (z:A) t t'.
        z IN ring_carrier f /\ t IN ring_carrier f /\ t' IN ring_carrier f /\
        ring_sub f z t = ring_sub f z t'
        ==> t = t'`,
    RING_TAC)
  and lemma2 = prove
   (`!f (b:A) c.
        b IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_sub f b (ring_sub f b c) = c`,
    RING_TAC) in
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t z:A.
        t IN ring_carrier f /\ z IN ring_carrier f
        ==> IMAGE (ring_matrix_vector_mul f
                    (ring_matrix_inv f
                      (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))))
                  (ring_vector_line f
                    (lambda i. if i = 1 then z else ring_1 f)) =
            ring_vector_line f
             (lambda i. if i = 1 then ring_sub f z t else ring_1 f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_AFFINE; RING_UNIT_1] THEN
    ASM_SIMP_TAC[RING_MAT2_AFFINE_ACTION; RING_UNIT_1; RING_INV_1; RING_NEG;
                 RING_MUL; RING_1; RING_MUL_LID; ring_sub];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(y:A^2->bool) IN ring_lines f` THEN
    ASM_SIMP_TAC[RING_LINES_2_CASES] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s)) y =
      IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s'))
            (y:A^2->bool)` THEN
    ASM_SIMP_TAC[RING_VECTOR_LINE_2_DISTINCT; RING_SUB; RING_MAT2_EQ] THEN
    DISCH_TAC THEN MATCH_MP_TAC lemma1 THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `z:A`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`y:A^2->bool`; `z:A^2->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_LINES_2_CASES] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_mat2 (ring_1 f) (ring_sub f b c) (ring_0 f) (ring_1 f):A^2^2` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_sub f b c:A` THEN ASM_SIMP_TAC[RING_SUB];
      ASM_SIMP_TAC[RING_SUB; lemma2]]]);;

let RING_LINES_2_TORUS_REGULAR = prove
 (`!(f:A ring).
        field f
        ==> (!y s s'.
                y IN ring_lines f /\
                ~(y = ring_vector_line f (ring_vector_basis f 1)) /\
                ~(y = ring_vector_line f
                        (lambda i. if i = 1 then ring_0 f else ring_1 f)) /\
                s IN {ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f) | c |
                      ring_unit f c} /\
                s' IN {ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f) | c |
                       ring_unit f c} /\
                IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s)) y =
                IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s')) y
                ==> s = s') /\
            (!y z. y IN ring_lines f /\
                   ~(y = ring_vector_line f (ring_vector_basis f 1)) /\
                   ~(y = ring_vector_line f
                         (lambda i. if i = 1 then ring_0 f else ring_1 f)) /\
                   z IN ring_lines f /\
                   ~(z = ring_vector_line f (ring_vector_basis f 1)) /\
                   ~(z = ring_vector_line f
                         (lambda i. if i = 1 then ring_0 f else ring_1 f))
                   ==> ?s. s IN {ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f) |
                                 c | ring_unit f c} /\
                           IMAGE (ring_matrix_vector_mul f
                                   (ring_matrix_inv f s)) y = z)`,
  let lemma1 = prove
   (`!(f:A ring) z c c'.
        field f /\ z IN ring_carrier f /\ c IN ring_carrier f /\
        c' IN ring_carrier f /\ ~(z = ring_0 f) /\ ~(c = ring_0 f) /\
        ~(c' = ring_0 f) /\
        ring_mul f (ring_inv f c) z = ring_mul f (ring_inv f c') z
        ==> c = c'`,
    FIELD_TAC)
  and lemma2 = prove
   (`!(f:A ring) b c.
        field f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(c = ring_0 f)
        ==> ~(ring_div f b c = ring_0 f) /\
            ring_mul f (ring_inv f (ring_div f b c)) b = c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN FIELD_TAC) in
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c z:A.
        ring_unit f c /\ z IN ring_carrier f
        ==> IMAGE (ring_matrix_vector_mul f
                    (ring_matrix_inv f
                      (ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f))))
                  (ring_vector_line f
                    (lambda i. if i = 1 then z else ring_1 f)) =
            ring_vector_line f
             (lambda i. if i = 1 then ring_mul f (ring_inv f c) z
                        else ring_1 f)`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_AFFINE; RING_0] THEN
    ASM_SIMP_TAC[RING_MAT2_AFFINE_ACTION; RING_UNIT_INV; RING_NEG; RING_MUL;
                 RING_INV; RING_0; RING_MUL_RZERO; RING_NEG_0;
                 RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A^2->bool.
        y IN ring_lines f /\
        ~(y = ring_vector_line f (ring_vector_basis f 1)) /\
        ~(y = ring_vector_line f
                (lambda i. if i = 1 then ring_0 f else ring_1 f))
        ==> ?z. z IN ring_carrier f /\ ~(z = ring_0 f) /\
                y = ring_vector_line f
                      (lambda i. if i = 1 then z else ring_1 f)`
  (LABEL_TAC "nz") THENL
   [GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_LINES_2_CASES] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "nz" (MP_TAC o SPEC `y:A^2->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A`] FIELD_UNIT) THEN
    MP_TAC(ISPECL [`f:A ring`; `c':A`] FIELD_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s)) y =
      IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s'))
            (y:A^2->bool)` THEN
    ASM_SIMP_TAC[RING_VECTOR_LINE_2_DISTINCT; RING_MUL; RING_INV;
                 RING_MAT2_EQ] THEN
    DISCH_TAC THEN MATCH_MP_TAC lemma1 THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `z:A`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`y:A^2->bool`; `z:A^2->bool`] THEN STRIP_TAC THEN
    USE_THEN "nz" (MP_TAC o SPEC `z:A^2->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "nz" (MP_TAC o SPEC `y:A^2->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`] lemma2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ring_unit f (ring_div f b c:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_DIV]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_mat2 (ring_div f b c) (ring_0 f) (ring_0 f) (ring_1 f):A^2^2` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_div f b c:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let RING_LINES_2_UNIPOTENT_FIXED = prove
 (`!(f:A ring).
        field f
        ==> {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
             t IN ring_carrier f} SUBSET
            group_carrier(general_linear_group f) /\
            (FINITE(ring_carrier f)
             ==> FINITE {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
                         t IN ring_carrier f}) /\
            (!s. s IN {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
                       t IN ring_carrier f}
                 ==> IMAGE (ring_matrix_vector_mul f s)
                           (ring_vector_line f (ring_vector_basis f 1)) =
                     ring_vector_line f (ring_vector_basis f 1))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1;
               RING_MAT2_AFFINE_ACTION] THEN
  SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]);;

let RING_LINES_2_TORUS_FIXED = prove
 (`!(f:A ring).
        field f
        ==> {ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f) | c |
             ring_unit f c} SUBSET
            group_carrier(general_linear_group f) /\
            (FINITE(ring_carrier f)
             ==> FINITE {ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f) | c |
                         ring_unit f c}) /\
            (!s. s IN {ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f) | c |
                       ring_unit f c}
                 ==> IMAGE (ring_matrix_vector_mul f s)
                           (ring_vector_line f (ring_vector_basis f 1)) =
                     ring_vector_line f (ring_vector_basis f 1) /\
                     IMAGE (ring_matrix_vector_mul f s)
                           (ring_vector_line f
                             (lambda i. if i = 1 then ring_0 f
                                        else ring_1 f)) =
                     ring_vector_line f
                      (lambda i. if i = 1 then ring_0 f else ring_1 f))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\c:A. ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f):A^2^2)
            (ring_carrier f)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MAT2_AFFINE_ACTION; RING_0; RING_MUL_RZERO;
                 RING_ADD_RZERO]]);;

let RING_LINES_2_THREE_POINTS = prove
 (`!(f:A ring).
        field f
        ==> ring_vector_line f (ring_vector_basis f 1:A^2) IN ring_lines f /\
            ring_vector_line f
              ((lambda i. if i = 1 then ring_0 f else ring_1 f):A^2) IN
            ring_lines f /\
            ~(ring_vector_line f
                ((lambda i. if i = 1 then ring_0 f else ring_1 f):A^2) =
              ring_vector_line f (ring_vector_basis f 1)) /\
            ?y:A^2->bool.
                y IN ring_lines f /\
                ~(y = ring_vector_line f (ring_vector_basis f 1)) /\
                ~(y = ring_vector_line f
                        (lambda i. if i = 1 then ring_0 f else ring_1 f))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  ASM_SIMP_TAC[RING_LINES_2_CASES; RING_VECTOR_LINE_2_DISTINCT; RING_0] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_0 f:A` THEN REWRITE_TAC[RING_0]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_vector_line f
     ((lambda i. if i = 1 then ring_1 f else ring_1 f):A^2)` THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_2_DISTINCT; RING_0; RING_1] THEN
  EXISTS_TAC `ring_1 f:A` THEN REWRITE_TAC[RING_1]);;

let GENERAL_LINEAR_GROUP_LINES_2_TRANSITIVE = prove
 (`!(f:A ring) (y:A^2->bool).
        field f /\ y IN ring_lines f
        ==> ?gm. gm IN group_carrier(general_linear_group f) /\
                 IMAGE (ring_matrix_vector_mul f gm)
                       (ring_vector_line f (ring_vector_basis f 1)) = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_LINES_2_CASES] THEN STRIP_TAC THENL
   [EXISTS_TAC
     `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 f):A^2^2` THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1; RING_0;
                 RING_MAT2_AFFINE_ACTION];
    EXISTS_TAC
     `ring_mat2 z (ring_1 f) (ring_1 f) (ring_0 f):A^2^2` THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                 RING_MUL_RZERO; RING_MUL_LID; RING_SUB_LZERO;
                 RING_UNIT_NEG; RING_UNIT_1] THEN
    REWRITE_TAC[ring_vector_basis] THEN
    ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1;
                 RING_MUL_RZERO; RING_MUL_RID; RING_MUL_LID;
                 RING_ADD_RZERO]]);;

(* ========================================================================= *)
(* The modules of GL2 of a finite field f on the functions on the lines of   *)
(* the plane, with values in a field k: the functions of sum 0 form an       *)
(* absolutely irreducible module when the number of lines is not 0 in k.     *)
(* ========================================================================= *)

let RING_LINES_AUGMENTATION_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (f:B ring) act.
        field k /\ field f /\ FINITE(ring_carrier f) /\
        (!gm h. gm IN group_carrier(general_linear_group f)
                ==> act gm h =
                    RESTRICTION (ring_lines f)
                     (\x:B^2->bool.
                        h (IMAGE (ring_matrix_vector_mul f
                                   (ring_matrix_inv f gm)) x))) /\
        ~(ring_of_num k (CARD(ring_carrier f) + 1) = ring_0 k)
        ==> absolutely_irreducible_group_module k (general_linear_group f)
              (permutation_augmentation_module (ring_lines f) k) act`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:B ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:B ring` RING_LINES_2_THREE_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPEC `f:B ring` RING_LINES_2_UNIPOTENT_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPEC `f:B ring` RING_LINES_2_UNIPOTENT_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
    `ring_lines (f:B ring):(B^2->bool)->bool`;
    `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
    `act:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`;
    `{ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
      t IN ring_carrier (f:B ring)}`;
    `ring_vector_line (f:B ring) (ring_vector_basis f 1:B^2)`]
   PERMUTATION_AUGMENTATION_ABSOLUTELY_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                  el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `y:B^2->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:B^2->bool` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:B^2->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_LINES_2_TRANSITIVE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* When the number of lines is 0 in k, the functions of sum 0 modulo the     *)
(* constants form an absolutely irreducible module, already for any subgroup *)
(* that contains the matrices (a b; 0 1).                                    *)
(* ------------------------------------------------------------------------- *)

let RING_LINES_HEART_ABSOLUTELY_IRREDUCIBLE_GEN = prove
 (`!(k:A ring) (f:B ring) act (hs:B^2^2->bool).
        field k /\ field f /\ FINITE(ring_carrier f) /\
        (!gm h. gm IN group_carrier(general_linear_group f)
                ==> act gm h =
                    RESTRICTION (ring_lines f)
                     (\x:B^2->bool.
                        h (IMAGE (ring_matrix_vector_mul f
                                   (ring_matrix_inv f gm)) x))) /\
        hs SUBSET group_carrier(general_linear_group f) /\
        (!a b. ring_unit f a /\ b IN ring_carrier f
               ==> ring_mat2 a b (ring_0 f) (ring_1 f) IN hs) /\
        ring_of_num k (CARD(ring_carrier f) + 1) = ring_0 k
        ==> absolutely_irreducible_group_module k
              (subgroup_generated (general_linear_group f) hs)
              (permutation_heart_module (ring_lines f) k)
              (group_quotient_module_action
                (permutation_augmentation_module (ring_lines f) k)
                (permutation_constants (ring_lines f) k) act)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "actf")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "aff")
     ASSUME_TAC)))))) THEN
  MP_TAC(ISPEC `f:B ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPEC `f:B ring` th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)))
   [RING_LINES_2_THREE_POINTS; RING_LINES_2_UNIPOTENT_FIXED;
    RING_LINES_2_UNIPOTENT_REGULAR; RING_LINES_2_TORUS_FIXED;
    RING_LINES_2_TORUS_REGULAR] THEN
  SUBGOAL_THEN
   `!a b. ring_unit f a /\ b IN ring_carrier f
          ==> ring_mat2 a b (ring_0 f) (ring_1 f) IN
              group_carrier(subgroup_generated (general_linear_group f)
                                               (hs:B^2^2->bool))`
  (LABEL_TAC "affin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "aff" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm:B^2^2.
        gm IN group_carrier(subgroup_generated (general_linear_group f) hs)
        ==> gm IN group_carrier(general_linear_group f)`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[GSYM SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (general_linear_group (f:B ring))
                        (hs:B^2^2->bool)`;
    `ring_lines (f:B ring):(B^2->bool)->bool`;
    `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
    `act:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`;
    `{ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
      t IN ring_carrier (f:B ring)}`;
    `{ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f) | c |
      ring_unit (f:B ring) c}`;
    `ring_vector_line (f:B ring) (ring_vector_basis f 1:B^2)`;
    `ring_vector_line (f:B ring)
      ((lambda i. if i = 1 then ring_0 f else ring_1 f):B^2)`]
   PERMUTATION_HEART_ABSOLUTELY_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                  el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
    REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES];
    REPEAT STRIP_TAC THEN USE_THEN "actf" MATCH_MP_TAC THEN
    USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "affin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    REPEAT STRIP_TAC THEN USE_THEN "affin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_0]]);;

let RING_LINES_HEART_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (f:B ring) act.
        field k /\ field f /\ FINITE(ring_carrier f) /\
        (!gm h. gm IN group_carrier(general_linear_group f)
                ==> act gm h =
                    RESTRICTION (ring_lines f)
                     (\x:B^2->bool.
                        h (IMAGE (ring_matrix_vector_mul f
                                   (ring_matrix_inv f gm)) x))) /\
        ring_of_num k (CARD(ring_carrier f) + 1) = ring_0 k
        ==> absolutely_irreducible_group_module k (general_linear_group f)
              (permutation_heart_module (ring_lines f) k)
              (group_quotient_module_action
                (permutation_augmentation_module (ring_lines f) k)
                (permutation_constants (ring_lines f) k) act)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:B ring`;
    `act:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`;
    `group_carrier(general_linear_group (f:B ring)):B^2^2->bool`]
   RING_LINES_HEART_ABSOLUTELY_IRREDUCIBLE_GEN) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; SUBSET_REFL;
                  IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE]);;

(* ========================================================================= *)
(* GL2(F_q) on the projective line over F_q = integer_mod_ring q, q prime,   *)
(* in the terms of FLT/cohshapiroind.ml: cuspidal_projline q and the         *)
(* action cuspidal_ind q k on the functions with values in k.                *)
(* ========================================================================= *)

let CUSPIDAL_PROJLINE_RING_LINES = prove
 (`!q. cuspidal_projline q = ring_lines (integer_mod_ring q)`,
  GEN_TAC THEN
  REWRITE_TAC[cuspidal_projline; ring_lines; ring_vector_line; ring_vector;
              DIMINDEX_2; SIMPLE_IMAGE] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let HAS_SIZE_CUSPIDAL_PROJLINE = prove
 (`!q. prime q ==> cuspidal_projline q HAS_SIZE (q + 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPEC `integer_mod_ring q` HAS_SIZE_RING_LINES_2) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; CUSPIDAL_PROJLINE_RING_LINES]);;

let CUSPIDAL_PROJLINE_FINITE = prove
 (`!q. prime q
       ==> FINITE(cuspidal_projline q) /\ ~(cuspidal_projline q = {}) /\
           CARD(cuspidal_projline q) = q + 1`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_CUSPIDAL_PROJLINE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `CARD({}:(int^2->bool)->bool) = q + 1` THEN
  REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC);;

let GROUP_ACTION_CUSPIDAL_PROJLINE = prove
 (`!q. group_action (general_linear_group (integer_mod_ring q))
                    (cuspidal_projline q)
                    (\m. IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                                                       m))`,
  REWRITE_TAC[CUSPIDAL_PROJLINE_RING_LINES;
              GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES]);;

let GROUP_MODULE_CUSPIDAL_IND = prove
 (`!q (k:A ring).
        group_module k (general_linear_group (integer_mod_ring q))
          (product_module (cuspidal_projline q)
                          (\L:int^2->bool. ring_module k))
          (cuspidal_ind q k)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `cuspidal_projline q`;
    `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
    `cuspidal_ind q (k:A ring)`] GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
  REWRITE_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE; cuspidal_ind;
              el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let GL2_PROJLINE_AUGMENTATION_SEQUENCE = prove
 (`!q (k:A ring).
        prime q /\ field k
        ==> group_module k (general_linear_group (integer_mod_ring q))
              (permutation_augmentation_module (cuspidal_projline q) k)
              (cuspidal_ind q k) /\
            group_module k (general_linear_group (integer_mod_ring q))
              (product_module (cuspidal_projline q)
                              (\L:int^2->bool. ring_module k))
              (cuspidal_ind q k) /\
            group_module k (general_linear_group (integer_mod_ring q))
              (ring_module k) (\(gm:int^2^2) (x:A). x) /\
            (?b. FINITE b /\
                 module_basis k
                  (permutation_augmentation_module (cuspidal_projline q) k)
                  b) /\
            (?b. FINITE b /\
                 module_basis k
                  (product_module (cuspidal_projline q)
                                  (\L:int^2->bool. ring_module k)) b) /\
            (?b. FINITE b /\ module_basis k (ring_module k) b) /\
            group_module_homomorphism k
              (general_linear_group (integer_mod_ring q))
              (permutation_augmentation_module (cuspidal_projline q) k,
               product_module (cuspidal_projline q)
                              (\L:int^2->bool. ring_module k))
              (cuspidal_ind q k,cuspidal_ind q k) (\x. x) /\
            group_module_homomorphism k
              (general_linear_group (integer_mod_ring q))
              (product_module (cuspidal_projline q)
                              (\L:int^2->bool. ring_module k),
               ring_module k)
              (cuspidal_ind q k,(\(gm:int^2^2) (x:A). x))
              (ring_sum k (cuspidal_projline q)) /\
            short_exact_module_sequence k
              (permutation_augmentation_module (cuspidal_projline q) k,
               product_module (cuspidal_projline q)
                              (\L:int^2->bool. ring_module k),
               ring_module k)
              ((\x. x),ring_sum k (cuspidal_projline q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `cuspidal_projline q`;
    `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
    `cuspidal_ind q (k:A ring)`] PERMUTATION_AUGMENTATION_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE;
                 CUSPIDAL_PROJLINE_FINITE] THEN
    REWRITE_TAC[cuspidal_ind; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    REWRITE_TAC[]]);;

let GL2_PROJLINE_HEART_SEQUENCE = prove
 (`!q (k:A ring).
        prime q /\ field k /\ ring_char k divides q + 1
        ==> group_module k (general_linear_group (integer_mod_ring q))
              (ring_module k) (\(gm:int^2^2) (x:A). x) /\
            group_module k (general_linear_group (integer_mod_ring q))
              (permutation_augmentation_module (cuspidal_projline q) k)
              (cuspidal_ind q k) /\
            group_module k (general_linear_group (integer_mod_ring q))
              (permutation_heart_module (cuspidal_projline q) k)
              (group_quotient_module_action
                (permutation_augmentation_module (cuspidal_projline q) k)
                (permutation_constants (cuspidal_projline q) k)
                (cuspidal_ind q k)) /\
            (?b. FINITE b /\ module_basis k (ring_module k) b) /\
            (?b. FINITE b /\
                 module_basis k
                  (permutation_augmentation_module (cuspidal_projline q) k)
                  b) /\
            (?b. FINITE b /\
                 module_basis k
                  (permutation_heart_module (cuspidal_projline q) k) b) /\
            group_module_homomorphism k
              (general_linear_group (integer_mod_ring q))
              (ring_module k,
               permutation_augmentation_module (cuspidal_projline q) k)
              ((\(gm:int^2^2) (x:A). x),cuspidal_ind q k)
              (\c. RESTRICTION (cuspidal_projline q)
                               (\L:int^2->bool. c)) /\
            group_module_homomorphism k
              (general_linear_group (integer_mod_ring q))
              (permutation_augmentation_module (cuspidal_projline q) k,
               permutation_heart_module (cuspidal_projline q) k)
              (cuspidal_ind q k,
               group_quotient_module_action
                (permutation_augmentation_module (cuspidal_projline q) k)
                (permutation_constants (cuspidal_projline q) k)
                (cuspidal_ind q k))
              (right_coset
                (FST(permutation_augmentation_module (cuspidal_projline q)
                                                     k))
                (permutation_constants (cuspidal_projline q) k)) /\
            short_exact_module_sequence k
              (ring_module k,
               permutation_augmentation_module (cuspidal_projline q) k,
               permutation_heart_module (cuspidal_projline q) k)
              ((\c. RESTRICTION (cuspidal_projline q) (\L:int^2->bool. c)),
               right_coset
                (FST(permutation_augmentation_module (cuspidal_projline q)
                                                     k))
                (permutation_constants (cuspidal_projline q) k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `cuspidal_projline q`;
    `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
    `cuspidal_ind q (k:A ring)`] PERMUTATION_HEART_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE; CUSPIDAL_PROJLINE_FINITE;
                 RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[cuspidal_ind; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    REWRITE_TAC[]]);;

let GL2_PROJLINE_HEART_NO_UNIPOTENT_FIXED = prove
 (`!q (k:A ring) v.
        prime q /\ field k /\ ring_char k divides q + 1 /\
        v IN group_carrier
              (FST(permutation_heart_module (cuspidal_projline q) k)) /\
        (!t. t IN ring_carrier (integer_mod_ring q)
             ==> group_quotient_module_action
                   (permutation_augmentation_module (cuspidal_projline q) k)
                   (permutation_constants (cuspidal_projline q) k)
                   (cuspidal_ind q k)
                   (ring_mat2 (ring_1 (integer_mod_ring q)) t
                              (ring_0 (integer_mod_ring q))
                              (ring_1 (integer_mod_ring q))) v = v)
        ==> v = group_id
                 (FST(permutation_heart_module (cuspidal_projline q) k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `cuspidal_projline q`;
    `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
    `cuspidal_ind q (k:A ring)`;
    `{ring_mat2 (ring_1 (integer_mod_ring q)) t
                (ring_0 (integer_mod_ring q))
                (ring_1 (integer_mod_ring q)) | t |
      t IN ring_carrier (integer_mod_ring q)}`;
    `ring_vector_line (integer_mod_ring q)
      (ring_vector_basis (integer_mod_ring q) 1:int^2)`]
   PERMUTATION_HEART_NO_FIXED_VECTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE; CUSPIDAL_PROJLINE_FINITE;
                 RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[cuspidal_ind; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP);
                CUSPIDAL_PROJLINE_RING_LINES] THEN
    MP_TAC(ISPEC `integer_mod_ring q` RING_LINES_2_THREE_POINTS) THEN
    MP_TAC(ISPEC `integer_mod_ring q` RING_LINES_2_UNIPOTENT_FIXED) THEN
    MP_TAC(ISPEC `integer_mod_ring q` RING_LINES_2_UNIPOTENT_REGULAR) THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
    STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `y:int^2->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[FORALL_IN_GSPEC]]);;

let GL2_PROJLINE_HEART_NO_SL2_FIXED = prove
 (`!q (k:A ring) v.
        prime q /\ field k /\ ring_char k divides q + 1 /\
        v IN group_carrier
              (FST(permutation_heart_module (cuspidal_projline q) k)) /\
        (!gm. gm IN group_carrier(special_linear_group (integer_mod_ring q))
              ==> group_quotient_module_action
                    (permutation_augmentation_module (cuspidal_projline q) k)
                    (permutation_constants (cuspidal_projline q) k)
                    (cuspidal_ind q k) gm v = v)
        ==> v = group_id
                 (FST(permutation_heart_module (cuspidal_projline q) k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GL2_PROJLINE_HEART_NO_UNIPOTENT_FIXED THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(t:int) IN ring_carrier (integer_mod_ring q)` THEN
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LID;
           RING_MUL_RZERO; RING_SUB_RZERO]);;

(* ========================================================================= *)
(* Characters on the matrices (a t; 0 1): conjugation, the number of fixed   *)
(* points on the lines, and the traces on a module of rank q - 1 without     *)
(* fixed vector of the unipotent matrices.                                   *)
(* ========================================================================= *)

let RING_MAT2_AFFINE_CONJUGATE = prove
 (`!(f:A ring) a b c d.
        field f /\ ring_unit f a /\ b IN ring_carrier f /\
        ring_unit f c /\ d IN ring_carrier f
        ==> group_mul (general_linear_group f)
              (ring_mat2 c d (ring_0 f) (ring_1 f))
              (group_mul (general_linear_group f)
                (ring_mat2 a b (ring_0 f) (ring_1 f))
                (group_inv (general_linear_group f)
                  (ring_mat2 c d (ring_0 f) (ring_1 f)))) =
            ring_mat2 a
             (ring_add f (ring_mul f c b)
                         (ring_mul f d (ring_sub f (ring_1 f) a)))
             (ring_0 f) (ring_1 f)`,
  let lemma = prove
   (`!(f:A ring) a b c d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_mul f c (ring_mul f a (ring_inv f c)) = a /\
            ring_add f
             (ring_mul f c
               (ring_add f
                 (ring_mul f a (ring_neg f (ring_mul f (ring_inv f c) d)))
                 b))
             d =
            ring_add f (ring_mul f c b)
                       (ring_mul f d (ring_sub f (ring_1 f) a))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN FIELD_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] FIELD_UNIT) THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`] FIELD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN `ring_inv f (c:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg f (ring_mul f (ring_inv f c) d):A IN ring_carrier f`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_AFFINE; RING_MATRIX_MUL_MAT2_AFFINE;
               RING_MUL; RING_ADD; RING_MAT2_EQ; lemma]);;

let RING_SUM_RING_LINES_2 = prove
 (`!(k:A ring) (f:B ring) (h:(B^2->bool)->A).
        field f /\ FINITE(ring_carrier f) /\
        h (ring_vector_line f (ring_vector_basis f 1)) IN ring_carrier k
        ==> ring_sum k (ring_lines f) h =
            ring_add k (h (ring_vector_line f (ring_vector_basis f 1)))
              (ring_sum k (ring_carrier f)
                (\z. h (ring_vector_line f
                         (lambda i. if i = 1 then z else ring_1 f))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_lines (f:B ring) =
    ring_vector_line f (ring_vector_basis f 1) INSERT
    IMAGE (\z. ring_vector_line f
                ((lambda i. if i = 1 then z else ring_1 f):B^2))
          (ring_carrier f)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_SIMP_TAC[RING_LINES_2_CASES; IN_INSERT; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_vector_line f (ring_vector_basis f 1) IN
      IMAGE (\z. ring_vector_line f
                  ((lambda i. if i = 1 then z else ring_1 f):B^2))
            (ring_carrier (f:B ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[RING_VECTOR_LINE_2_DISTINCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_IMAGE] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\z. ring_vector_line (f:B ring)
          ((lambda i. if i = 1 then z else ring_1 f):B^2)`;
    `h:(B^2->bool)->A`; `ring_carrier (f:B ring)`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_SMT_TAC[RING_VECTOR_LINE_2_DISTINCT];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* A module M with a finite basis and an action of GL2 of a finite field f   *)
(* without nonzero vector fixed by the matrices (1 t; 0 1): the sum of the   *)
(* translates of any vector under these matrices is fixed by them, hence 0,  *)
(* and so the traces of the elements (1 t; 0 1) gm, t in f, add up to 0.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_UNIPOTENT_TRACE_SUM = prove
 (`!(b:A ring) (f:B ring) (M:C group#(A->C->C)) act (bs:C->bool).
        field f /\ FINITE(ring_carrier f) /\
        group_module b (general_linear_group f) M act /\
        FINITE bs /\ module_basis b M bs /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> !gm. gm IN group_carrier(general_linear_group f)
                 ==> ring_sum b (ring_carrier f)
                       (\t. module_trace b M
                             (act (ring_matrix_mul f
                                    (ring_mat2 (ring_1 f) t (ring_0 f)
                                               (ring_1 f)) gm))) =
                     ring_0 b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
     (K ALL_TAC))))) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  MP_TAC(ISPEC `f:B ring` RING_LINES_2_UNIPOTENT_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "usub" o GEN_REWRITE_RULE I [SUBSET])
   (CONJUNCTS_THEN2 (LABEL_TAC "ufin") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) IN
            {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
             t IN ring_carrier (f:B ring)}`
  (LABEL_TAC "uin") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
     t IN ring_carrier (f:B ring)} subgroup_of general_linear_group f`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_LINES_2_UNIPOTENT_FIXED] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[RING_MATRIX_1_MAT2] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "uin" MATCH_MP_TAC THEN REWRITE_TAC[RING_0];
      X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_AFFINE; RING_UNIT_1; RING_INV_1] THEN
      USE_THEN "uin" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_1];
      X_GEN_TAC `t:B` THEN DISCH_TAC THEN X_GEN_TAC `t':B` THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_MUL_LID] THEN
      USE_THEN "uin" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nofix") THEN
  SUBGOAL_THEN
   `!x:C. x IN group_carrier(FST M)
          ==> group_sum (FST M)
                {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
                 t IN ring_carrier (f:B ring)}
                (\s. (act:B^2^2->C->C) s x) =
              group_id(FST(M:C group#(A->C->C)))`
  (LABEL_TAC "nu") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_SUM_EQ_ID THEN
    MAP_EVERY EXISTS_TAC
     [`b:A ring`; `general_linear_group (f:B ring):(B^2^2)group`] THEN
    ASM_REWRITE_TAC[FORALL_IN_GSPEC];
    ALL_TAC] THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN
  ABBREV_TAC
   `us = {ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) | t |
          t IN ring_carrier (f:B ring)}` THEN
X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`b:A ring`; `M:C group#(A->C->C)`;
    `\s:B^2^2. (act:B^2^2->C->C)
                 (group_mul (general_linear_group f) s gm)`;
    `us:B^2^2->bool`; `bs:C->bool`] MODULE_TRACE_GROUP_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "ahom" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace b (M:C group#(A->C->C))
      (\x:C. group_sum (FST M) us
               (\i. (act:B^2^2->C->C)
                      (group_mul (general_linear_group f) i gm) x)) =
    ring_0 b`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `module_trace b (M:C group#(A->C->C)) (\x:C. group_id (FST M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN X_GEN_TAC `x:C` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (FST(M:C group#(A->C->C))) us
          (\s:B^2^2. (act:B^2^2->C->C) s (act gm x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:B^2^2` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "amul" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        USE_THEN "nu" MATCH_MP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC MODULE_TRACE_ZERO THEN EXISTS_TAC `bs:C->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN EXPAND_TAC "us" THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  MP_TAC(ISPECL
   [`b:A ring`;
    `\t:B. ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f):B^2^2`;
    `\i:B^2^2. module_trace b (M:C group#(A->C->C))
                ((act:B^2^2->C->C)
                  (group_mul (general_linear_group f) i gm))`;
    `ring_carrier (f:B ring)`] RING_SUM_IMAGE) THEN
  REWRITE_TAC[RING_MAT2_EQ; o_DEF] THEN
  ANTS_TAC THENL [SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let RING_LINES_2_AFFINE_FIXED_SUM = prove
 (`!(k:A ring) (f:B ring) a t.
        field f /\ FINITE(ring_carrier f) /\
        ring_unit f a /\ t IN ring_carrier f
        ==> ring_sum k (ring_lines f)
              (\x. if IMAGE (ring_matrix_vector_mul f
                              (ring_mat2 a t (ring_0 f) (ring_1 f))) x = x
                   then ring_1 k else ring_0 k) =
            if a = ring_1 f
            then if t = ring_0 f
                 then ring_of_num k (CARD(ring_carrier f) + 1)
                 else ring_1 k
            else ring_add k (ring_1 k) (ring_1 k)`,
  let lemma1 = prove
   (`!(f:A ring) z t.
        field f /\ z IN ring_carrier f /\ t IN ring_carrier f
        ==> (ring_add f (ring_mul f (ring_1 f) z) t = z <=> t = ring_0 f)`,
    FIELD_TAC)
  and lemma2 = prove
   (`!(f:A ring) a z t.
        field f /\ a IN ring_carrier f /\ z IN ring_carrier f /\
        t IN ring_carrier f /\ ~(a = ring_1 f)
        ==> (ring_add f (ring_mul f a z) t = z <=>
             z = ring_div f t (ring_sub f (ring_1 f) a))`,
    FIELD_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_sum k (ring_lines f)
      (\x:B^2->bool.
           if IMAGE (ring_matrix_vector_mul f
                      (ring_mat2 a t (ring_0 f) (ring_1 f))) x = x
           then ring_1 k else ring_0 k) =
    ring_add k (ring_1 k)
      (ring_sum k (ring_carrier f)
        (\z:B. if ring_add f (ring_mul f a z) t = z
               then ring_1 k else ring_0 (k:A ring)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `f:B ring`;
      `\x:B^2->bool.
           if IMAGE (ring_matrix_vector_mul f
                      (ring_mat2 a t (ring_0 f) (ring_1 f))) x = x
           then ring_1 k else ring_0 (k:A ring)`]
     RING_SUM_RING_LINES_2) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MAT2_AFFINE_ACTION; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MAT2_AFFINE_ACTION] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MAT2_AFFINE_ACTION; RING_VECTOR_LINE_2_DISTINCT;
                 RING_ADD; RING_MUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `a:B = ring_1 f` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `t:B = ring_0 f` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `ring_sum k (ring_carrier f)
         (\z:B. if ring_add f (ring_mul f (ring_1 f) z) (ring_0 f) = z
                then ring_1 k else ring_0 (k:A ring)) =
        ring_sum k (ring_carrier f) (\z. ring_1 k)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_OF_NUM_ADD; RING_OF_NUM_1;
                   RING_MUL_RID; RING_OF_NUM] THEN
      MATCH_MP_TAC RING_ADD_SYM THEN REWRITE_TAC[RING_OF_NUM; RING_1];
      SUBGOAL_THEN
       `ring_sum k (ring_carrier f)
         (\z:B. if ring_add f (ring_mul f (ring_1 f) z) t = z
                then ring_1 k else ring_0 (k:A ring)) =
        ring_sum k (ring_carrier f) (\z. ring_0 k)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[lemma1];
        SIMP_TAC[RING_SUM_0; RING_ADD_RZERO; RING_1]]];
    SUBGOAL_THEN
     `ring_sum k (ring_carrier f)
       (\z:B. if ring_add f (ring_mul f a z) t = z
              then ring_1 k else ring_0 (k:A ring)) =
      ring_sum k (ring_carrier f)
       (\z. if z = ring_div f t (ring_sub f (ring_1 f) a)
            then ring_1 k else ring_0 k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[lemma2];
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_DIV; RING_SUB; RING_1]]]);;

(* ------------------------------------------------------------------------- *)
(* A module with a finite basis of q - 1 elements over an integral domain b  *)
(* of characteristic 0, with an action of GL2 of a field f with q elements   *)
(* and without nonzero vector fixed by the matrices (1 t; 0 1): the sum of   *)
(* the translates under these matrices is 0, and with the conjugations among *)
(* the matrices (a t; 0 1) this gives their traces: q - 1 at the identity,   *)
(* -1 at (1 t; 0 1), t <> 0, and 0 at (a t; 0 1), a <> 1.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_AFFINE_TRACE_NO_UNIPOTENT_FIXED = prove
 (`!(b:A ring) (f:B ring) (M:C group#(A->C->C)) act (bs:C->bool).
        integral_domain b /\ ring_char b = 0 /\
        field f /\ FINITE(ring_carrier f) /\
        group_module b (general_linear_group f) M act /\
        FINITE bs /\ module_basis b M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> !a t. ring_unit f a /\ t IN ring_carrier f
                  ==> module_trace b M
                        (act (ring_mat2 a t (ring_0 f) (ring_1 f))) =
                      if a = ring_1 f
                      then if t = ring_0 f then ring_of_num b (CARD bs)
                           else ring_neg b (ring_1 b)
                      else ring_0 b`,
  let rl1 = prove
   (`!r (n:A) c.
        n IN ring_carrier r /\ c IN ring_carrier r /\
        ring_mul r n c = ring_sub r (ring_0 r) n
        ==> ring_mul r n (ring_add r c (ring_1 r)) = ring_0 r`,
    RING_TAC)
  and rl2 = prove
   (`!r (c:A).
        c IN ring_carrier r /\ ring_add r c (ring_1 r) = ring_0 r
        ==> c = ring_neg r (ring_1 r)`,
    RING_TAC)
  and fl1 = prove
   (`!(f:A ring) a t.
        field f /\ a IN ring_carrier f /\ t IN ring_carrier f /\
        ~(a = ring_1 f)
        ==> ring_add f (ring_mul f (ring_1 f) (ring_0 f))
                       (ring_mul f (ring_div f t (ring_sub f (ring_1 f) a))
                                   (ring_sub f (ring_1 f) a)) = t`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "ch0" o GEN_REWRITE_RULE I [RING_CHAR_EQ_0])
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "card")
     MP_TAC)))))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "aid" o CONJUNCT1 o CONJUNCT2)) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  DISCH_THEN(fun nofix ->
    MP_TAC(ISPECL
     [`b:A ring`; `f:B ring`; `M:C group#(A->C->C)`; `act:B^2^2->C->C`;
      `bs:C->bool`] GROUP_MODULE_UNIPOTENT_TRACE_SUM) THEN
    ASM_REWRITE_TAC[nofix]) THEN
  DISCH_THEN(LABEL_TAC "star") THEN
  SUBGOAL_THEN
   `!gm h. gm IN group_carrier(general_linear_group (f:B ring)) /\
          h IN group_carrier(general_linear_group f)
          ==> module_trace b (M:C group#(A->C->C))
               ((act:B^2^2->C->C)
                 (group_mul (general_linear_group f) h
                   (group_mul (general_linear_group f) gm
                     (group_inv (general_linear_group f) h)))) =
              module_trace b M (act gm)`
  (LABEL_TAC "conj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`b:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
      `M:C group#(A->C->C)`; `act:B^2^2->C->C`; `bs:C->bool`;
      `gm:B^2^2`; `h:B^2^2`] GROUP_CHARACTER_CONJ) THEN
    ASM_REWRITE_TAC[group_character];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group (f:B ring))
        ==> module_trace b (M:C group#(A->C->C)) ((act:B^2^2->C->C) gm) IN
            ring_carrier b`
  (LABEL_TAC "tcar") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `bs:C->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace b (M:C group#(A->C->C))
     ((act:B^2^2->C->C)
       (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 (f:B ring)))) =
    ring_of_num b (CARD(bs:C->bool))`
  (LABEL_TAC "tr1") THENL
   [TRANS_TAC EQ_TRANS
     `module_trace b (M:C group#(A->C->C)) (\x:C. x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN
      REWRITE_TAC[GSYM RING_MATRIX_1_MAT2;
                  GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      USE_THEN "aid" ACCEPT_TAC;
      MATCH_MP_TAC MODULE_TRACE_ID THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f /\ ~(t = ring_0 f)
        ==> module_trace b (M:C group#(A->C->C))
             ((act:B^2^2->C->C)
               (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 (f:B ring)))) =
            module_trace b M
             (act (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 f)))`
  (LABEL_TAC "tru") THENL
   [X_GEN_TAC `t:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit f (t:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`f:B ring`; `ring_1 f:B`; `ring_1 f:B`; `t:B`; `ring_0 f:B`]
     RING_MAT2_AFFINE_CONJUGATE) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_1; RING_0; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB; RING_ADD_RZERO] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "conj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1; RING_1;
                 RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a t. ring_unit f a /\ t IN ring_carrier f
          ==> ring_mat2 a t (ring_0 f) (ring_1 f) IN
              group_carrier(general_linear_group (f:B ring))`
  (LABEL_TAC "ain") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier f DELETE ring_0 (f:B ring)) /\
    CARD(ring_carrier f DELETE ring_0 (f:B ring)) = CARD(bs:C->bool) /\
    ~(CARD(bs:C->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; RING_0] THEN
    MATCH_MP_TAC(ARITH_RULE
     `n + 1 = m /\ ~(m - 1 = 0) ==> m - 1 = n /\ ~(n = 0)`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_0 (f:B ring)`; `ring_carrier (f:B ring)`]
      CARD_DELETE) THEN
    ASM_SIMP_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_DELETE] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ring_1 f:B` THEN
    ASM_REWRITE_TAC[IN_DELETE; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace b (M:C group#(A->C->C))
     ((act:B^2^2->C->C)
       (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 (f:B ring)))) =
    ring_neg b (ring_1 b)`
  (LABEL_TAC "c1") THENL
   [SUBGOAL_THEN
     `module_trace b (M:C group#(A->C->C))
       ((act:B^2^2->C->C)
         (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 (f:B ring)))) IN
      ring_carrier b`
    ASSUME_TAC THENL
     [USE_THEN "tcar" MATCH_MP_TAC THEN USE_THEN "ain" MATCH_MP_TAC THEN
      REWRITE_TAC[RING_UNIT_1; RING_1];
      ALL_TAC] THEN
    ABBREV_TAC
     `c = module_trace b (M:C group#(A->C->C))
           ((act:B^2^2->C->C)
             (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f)
                        (ring_1 (f:B ring))))` THEN
    USE_THEN "star" (MP_TAC o SPEC
     `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 (f:B ring))`) THEN
    ANTS_TAC THENL
     [USE_THEN "ain" MATCH_MP_TAC THEN REWRITE_TAC[RING_UNIT_1; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum b (ring_carrier f)
       (\t. module_trace b (M:C group#(A->C->C))
             ((act:B^2^2->C->C)
               (ring_matrix_mul f
                 (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))
                 (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                            (ring_1 (f:B ring)))))) =
      ring_sum b (ring_carrier f)
       (\t. module_trace b M
             (act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_0;
                   RING_MUL_LID; RING_ADD_LZERO];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`b:A ring`;
      `\t:B. module_trace b (M:C group#(A->C->C))
              ((act:B^2^2->C->C)
                (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)))`;
      `ring_carrier (f:B ring)`; `ring_0 f:B`] RING_SUM_DELETE) THEN
    ASM_REWRITE_TAC[RING_0; RING_OF_NUM] THEN
    SUBGOAL_THEN
     `ring_sum b (ring_carrier f DELETE ring_0 f)
       (\t:B. module_trace b (M:C group#(A->C->C))
               ((act:B^2^2->C->C)
                 (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)))) =
      ring_mul b (ring_of_num b (CARD(bs:C->bool))) c`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum b (ring_carrier f DELETE ring_0 (f:B ring))
                 (\t:B. c:A)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_DELETE] THEN
        X_GEN_TAC `t:B` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "tru" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_SUM_CONST]];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`b:A ring`; `ring_of_num b (CARD(bs:C->bool)):A`;
      `ring_add b c (ring_1 b):A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_ADD; RING_1; rl1] THEN
    DISCH_TAC THEN MATCH_MP_TAC rl2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a t. ring_unit f a /\ ~(a = ring_1 f) /\ t IN ring_carrier f
          ==> module_trace b (M:C group#(A->C->C))
               ((act:B^2^2->C->C)
                 (ring_mat2 a t (ring_0 f) (ring_1 (f:B ring)))) =
              ring_0 b`
  (LABEL_TAC "tra") THENL
   [MAP_EVERY X_GEN_TAC [`a:B`; `t:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN
     `module_trace b (M:C group#(A->C->C))
       ((act:B^2^2->C->C)
         (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring)))) IN
      ring_carrier b`
    ASSUME_TAC THENL
     [USE_THEN "tcar" MATCH_MP_TAC THEN USE_THEN "ain" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    ABBREV_TAC
     `e = module_trace b (M:C group#(A->C->C))
           ((act:B^2^2->C->C)
             (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring))))` THEN
    SUBGOAL_THEN
     `!s. s IN ring_carrier f
          ==> module_trace b (M:C group#(A->C->C))
               ((act:B^2^2->C->C)
                 (ring_mat2 a s (ring_0 f) (ring_1 (f:B ring)))) = e`
    (LABEL_TAC "same") THENL
     [X_GEN_TAC `s:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`f:B ring`; `a:B`; `ring_0 f:B`; `ring_1 f:B`;
        `ring_div f s (ring_sub f (ring_1 f) a):B`]
       RING_MAT2_AFFINE_CONJUGATE) THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_0; RING_DIV; RING_SUB; RING_1; fl1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "e" THEN
      USE_THEN "conj" MATCH_MP_TAC THEN
      CONJ_TAC THEN USE_THEN "ain" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_0; RING_DIV; RING_SUB; RING_1];
      ALL_TAC] THEN
    USE_THEN "star" (MP_TAC o SPEC
     `ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring))`) THEN
    ANTS_TAC THENL
     [USE_THEN "ain" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum b (ring_carrier f)
       (\t. module_trace b (M:C group#(A->C->C))
             ((act:B^2^2->C->C)
               (ring_matrix_mul f
                 (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))
                 (ring_mat2 a (ring_0 f) (ring_0 f)
                            (ring_1 (f:B ring)))))) =
      ring_sum b (ring_carrier f) (\t:B. e:A)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_0;
                   RING_MUL_LID; RING_ADD_LZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CONST] THEN
    MP_TAC(ISPECL
     [`b:A ring`; `ring_of_num b (CARD(ring_carrier (f:B ring))):A`;
      `e:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ch0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "card" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN DISCH_TAC THEN
    USE_THEN "same" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `t:B`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `a:B = ring_1 f` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `t:B = ring_0 f` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tru" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "tra" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A matrix that fixes a line is conjugate to a scalar times a matrix        *)
(* (a t; 0 1): an induction principle for properties of such matrices.       *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_FIXING_INFINITY = prove
 (`!(f:A ring) a b c d.
        field f /\
        ring_mat2 a b c d IN group_carrier(general_linear_group f) /\
        IMAGE (ring_matrix_vector_mul f (ring_mat2 a b c d))
              (ring_vector_line f (ring_vector_basis f 1)) =
        ring_vector_line f (ring_vector_basis f 1)
        ==> c = ring_0 f`,
  let lemma = prove
   (`!(f:A ring) b d.
        b IN ring_carrier f /\ d IN ring_carrier f
        ==> ring_sub f (ring_mul f (ring_0 f) d) (ring_mul f b (ring_0 f)) =
            ring_0 f`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; ring_vector_basis] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN `~(a:A = ring_0 f /\ c = ring_0 f)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC
     `ring_unit f (ring_sub f (ring_mul f a d) (ring_mul f b c):A)` THEN
    ASM_SIMP_TAC[lemma; FIELD_UNIT];
    ALL_TAC] THEN
  UNDISCH_TAC
   `IMAGE (ring_matrix_vector_mul f (ring_mat2 a b c d))
          (ring_vector_line f
            ((lambda i. if i = 1 then ring_1 f else ring_0 f):A^2)) =
    ring_vector_line f (lambda i. if i = 1 then ring_1 f else ring_0 f)` THEN
  ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_2_EQ; RING_0; RING_1; RING_MUL_RZERO;
               RING_MUL_LID] THEN
  MESON_TAC[]);;

let RING_MAT2_UPPER_SCALAR_AFFINE = prove
 (`!(f:A ring) a b d.
        field f /\ ring_unit f a /\ b IN ring_carrier f /\ ring_unit f d
        ==> ring_mat2 a b (ring_0 f) d =
            ring_matrix_mul f (ring_matrix_scalar f d)
             (ring_mat2 (ring_div f a d) (ring_div f b d)
                        (ring_0 f) (ring_1 f))`,
  let lemma = prove
   (`!(f:A ring) a b d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_add f (ring_mul f d (ring_div f a d))
                       (ring_mul f (ring_0 f) (ring_0 f)) = a /\
            ring_add f (ring_mul f d (ring_div f b d))
                       (ring_mul f (ring_0 f) (ring_1 f)) = b /\
            ring_add f (ring_mul f (ring_0 f) (ring_div f a d))
                       (ring_mul f d (ring_0 f)) = ring_0 f /\
            ring_add f (ring_mul f (ring_0 f) (ring_div f b d))
                       (ring_mul f d (ring_1 f)) = d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN FIELD_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] FIELD_UNIT) THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] FIELD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_DIV; RING_0; RING_1; RING_MAT2_EQ;
               lemma]);;

let GENERAL_LINEAR_GROUP_2_FIXED_LINE_INDUCT = prove
 (`!(f:A ring) (P:A^2^2->bool).
        field f /\
        (!gm h. gm IN group_carrier(general_linear_group f) /\
                h IN group_carrier(general_linear_group f) /\ P gm
                ==> P (group_mul (general_linear_group f) h
                        (group_mul (general_linear_group f) gm
                          (group_inv (general_linear_group f) h)))) /\
        (!d gm. ring_unit f d /\
                gm IN group_carrier(general_linear_group f) /\ P gm
                ==> P (ring_matrix_mul f (ring_matrix_scalar f d) gm)) /\
        (!a t. ring_unit f a /\ t IN ring_carrier f
               ==> P (ring_mat2 a t (ring_0 f) (ring_1 f)))
        ==> !gm. gm IN group_carrier(general_linear_group f) /\
                 (?x. x IN ring_lines f /\
                      IMAGE (ring_matrix_vector_mul f gm) x = x)
                 ==> P gm`,
  let lemma = GROUP_RULE
   `!G (x:A) y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G y
             (group_mul G (group_mul G (group_inv G y) (group_mul G x y))
                          (group_inv G y)) = x` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pconj")
   (CONJUNCTS_THEN2 (LABEL_TAC "pscal") (LABEL_TAC "paff")))) THEN
  SUBGOAL_THEN
   `!m:A^2^2.
        m IN group_carrier(general_linear_group f) /\
        IMAGE (ring_matrix_vector_mul f m)
              (ring_vector_line f (ring_vector_basis f 1)) =
        ring_vector_line f (ring_vector_basis f 1)
        ==> P m`
  (LABEL_TAC "upper") THENL
   [REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `d:A`]
      RING_MAT2_FIXING_INFINITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2_UPPER]) THEN
    ASM_SIMP_TAC[RING_MAT2_UPPER_SCALAR_AFFINE] THEN
    USE_THEN "pscal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
     [RING_UNIT_IN_CARRIER] THEN
    SUBGOAL_THEN
     `ring_unit f (ring_div f a d:A) /\ ring_div f b d IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_DIV; RING_DIV; RING_UNIT_IN_CARRIER];
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE]];
    ALL_TAC] THEN
  X_GEN_TAC `gm:A^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:A^2->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `x:A^2->bool`]
    GENERAL_LINEAR_GROUP_LINES_2_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `f:A ring` RING_LINES_2_THREE_POINTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul f
            (group_mul (general_linear_group f)
              (group_inv (general_linear_group f) h)
              (group_mul (general_linear_group f) gm h)))
          (ring_vector_line f (ring_vector_basis f 1)) =
    ring_vector_line f (ring_vector_basis f 1:A^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (f:A ring):(A^2^2)group`;
      `ring_lines (f:A ring):(A^2->bool)->bool`;
      `\m:A^2^2. IMAGE (ring_matrix_vector_mul (f:A ring) m)`;
      `group_inv (general_linear_group f) (h:A^2^2)`;
      `group_mul (general_linear_group f) gm (h:A^2^2)`;
      `ring_vector_line (f:A ring) (ring_vector_basis f 1:A^2)`]
     GROUP_ACTION_MUL) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL;
                 GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`general_linear_group (f:A ring):(A^2^2)group`;
      `ring_lines (f:A ring):(A^2->bool)->bool`;
      `\m:A^2^2. IMAGE (ring_matrix_vector_mul (f:A ring) m)`;
      `gm:A^2^2`; `h:A^2^2`;
      `ring_vector_line (f:A ring) (ring_vector_basis f 1:A^2)`]
     GROUP_ACTION_MUL) THEN
    ASM_SIMP_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN
     `IMAGE (ring_matrix_vector_mul f (h:A^2^2))
            (ring_vector_line f (ring_vector_basis f 1:A^2)) =
      (x:A^2->bool)`
     (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`general_linear_group (f:A ring):(A^2^2)group`;
      `ring_lines (f:A ring):(A^2->bool)->bool`;
      `\m:A^2^2. IMAGE (ring_matrix_vector_mul (f:A ring) m)`;
      `h:A^2^2`;
      `ring_vector_line (f:A ring) (ring_vector_basis f 1:A^2)`]
     GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:A^2^2->bool)
     (group_mul (general_linear_group f)
       (group_inv (general_linear_group f) h)
       (group_mul (general_linear_group f) gm h))`
  ASSUME_TAC THENL
   [USE_THEN "upper" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  REMOVE_THEN "pconj" (MP_TAC o SPECL
   [`group_mul (general_linear_group f)
       (group_inv (general_linear_group f) h)
       (group_mul (general_linear_group f) gm (h:A^2^2))`; `h:A^2^2`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; lemma]);;

let GENERAL_LINEAR_GROUP_2_EIGENVALUE_FIXED_LINE = prove
 (`!(f:A ring) (gm:A^2^2) c.
        field f /\ gm IN group_carrier(general_linear_group f) /\
        c IN ring_carrier f /\
        ring_add f
          (ring_sub f (ring_pow f c 2)
                      (ring_mul f (ring_matrix_trace f gm) c))
          (ring_matrix_det f gm) = ring_0 f
        ==> ?x. x IN ring_lines f /\
                IMAGE (ring_matrix_vector_mul f gm) x = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `gm:A^2^2`; `c:A`]
    RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_POW_2] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_vector_line f (w:A^2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN EXISTS_TAC `w:A^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE] THEN
  MATCH_MP_TAC RING_VECTOR_LINE_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `gm:A^2^2`; `w:A^2`]
    RING_MATRIX_VECTOR_MUL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_vector f (w:A^2)` THEN REWRITE_TAC[ring_vector] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MUL_LZERO]);;

let RING_MATRIX_SCALAR_FIXES_LINES = prove
 (`!(f:A ring) d (x:A^2->bool).
        field f /\ ring_unit f d /\ x IN ring_lines f
        ==> IMAGE (ring_matrix_vector_mul f (ring_matrix_scalar f d)) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring`
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_LINES_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_matrix_scalar f (d:A):A^2^2` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* Comparison of characters. A free module over an integral domain b of      *)
(* characteristic 0 with a basis of q - 1 elements, with an action of GL2 of *)
(* a field f with q elements that is trivial on the scalars, has no nonzero  *)
(* vector fixed by the matrices (1 t; 0 1), and whose traces plus 2 at the   *)
(* matrices without eigenvalue in f are in the kernel of pl : b -> k: then   *)
(* pl(trace) + 2 is the trace on the functions on the lines, everywhere.     *)
(* ========================================================================= *)

let GL2_LATTICE_CHARACTER_LINES = prove
 (`!(b:B ring) (k:A ring) (f:D ring) pl rhoL (s:C->bool).
        integral_domain b /\ ring_char b = 0 /\
        ~(ring_1 k = ring_0 k) /\ ring_homomorphism (b,k) pl /\
        field f /\ FINITE(ring_carrier f) /\
        FINITE s /\ CARD s + 1 = CARD(ring_carrier f) /\
        group_module b (general_linear_group f) (free_module b s) rhoL /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST(free_module b s))
               ==> rhoL (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST(free_module b s)) /\
             (!t. t IN ring_carrier f
                  ==> rhoL (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST(free_module b s))) /\
        (!gm. gm IN group_carrier(general_linear_group f) /\
              ~(?c. c IN ring_carrier f /\
                    ring_add f
                     (ring_sub f (ring_pow f c 2)
                                 (ring_mul f (ring_matrix_trace f gm) c))
                     (ring_matrix_det f gm) = ring_0 f)
              ==> pl (ring_add b
                       (module_trace b (free_module b s) (rhoL gm))
                       (ring_of_num b 2)) = ring_0 k)
        ==> !gm. gm IN group_carrier(general_linear_group f)
                 ==> ring_add k
                       (pl (module_trace b (free_module b s) (rhoL gm)))
                       (ring_add k (ring_1 k) (ring_1 k)) =
                     ring_sum k (ring_lines f)
                       (\x:D^2->bool.
                            if IMAGE (ring_matrix_vector_mul f gm) x = x
                            then ring_1 k else ring_0 k)`,
  let rl1 = prove
   (`!r (n:A). n IN ring_carrier r
        ==> ring_add r n (ring_add r (ring_1 r) (ring_1 r)) =
            ring_add r (ring_add r n (ring_1 r)) (ring_1 r)`,
    RING_TAC)
  and rl2 = prove
   (`!r:A ring. ring_add r (ring_neg r (ring_1 r))
                          (ring_add r (ring_1 r) (ring_1 r)) = ring_1 r`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "card")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "centre")
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix") (LABEL_TAC "ell")))))))))))) THEN
  ABBREV_TAC
   `act = \(gm:D^2^2) (h:(D^2->bool)->A).
             RESTRICTION (ring_lines (f:D ring))
              (\x:D^2->bool.
                   h (IMAGE (ring_matrix_vector_mul f
                              (ring_matrix_inv f gm)) x))` THEN
  SUBGOAL_THEN
   `!gm h. gm IN group_carrier(general_linear_group f)
           ==> (act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)) gm h =
               RESTRICTION (ring_lines f)
                (\x:D^2->bool.
                     h (IMAGE (ring_matrix_vector_mul f
                                (ring_matrix_inv f gm)) x))`
  (LABEL_TAC "actf") THENL
   [EXPAND_TAC "act" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?bs:(C->B)->bool.
        FINITE bs /\ module_basis (b:B ring) (free_module b (s:C->bool)) bs /\
        CARD bs = CARD s`
  (X_CHOOSE_THEN `bs:(C->B)->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `IMAGE (free_module_basis (b:B ring) (s:C->bool)) s` THEN
    ASM_REWRITE_TAC[MODULE_BASIS_FREE_MODULE] THEN
    CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`b:B ring`; `s:C->bool`]
      FREE_MODULE_BASIS_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `integral_domain (b:B ring)` THEN
    SIMP_TAC[integral_domain];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `f:D ring`; `free_module (b:B ring) (s:C->bool)`;
    `rhoL:D^2^2->(C->B)->(C->B)`; `bs:(C->B)->bool`]
   GROUP_MODULE_AFFINE_TRACE_NO_UNIPOTENT_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "taff")] THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN
  MP_TAC(ISPEC `f:D ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> module_trace k
               (product_module (ring_lines f) (\x:D^2->bool. ring_module k))
               ((act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)) gm) =
             ring_sum k (ring_lines f)
               (\x. if IMAGE (ring_matrix_vector_mul f gm) x = x
                    then ring_1 k else ring_0 (k:A ring))`
  (LABEL_TAC "psi") THENL
   [X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
      `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`; `gm:D^2^2`]
     PERMUTATION_MODULE_TRACE) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f)
      (product_module (ring_lines f) (\x:D^2->bool. ring_module (k:A ring)))
      (act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
      `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`]
     GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bp. FINITE bp /\
         module_basis k
          (product_module (ring_lines f)
                          (\x:D^2->bool. ring_module (k:A ring))) bp`
  (X_CHOOSE_THEN `bp:((D^2->bool)->A)->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `IMAGE (free_module_basis (k:A ring) (ring_lines (f:D ring)))
            (ring_lines f:(D^2->bool)->bool)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; PERMUTATION_MODULE_FREE;
                 MODULE_BASIS_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!gm h. gm IN group_carrier(general_linear_group f) /\
            h IN group_carrier(general_linear_group f)
            ==> module_trace b (free_module b (s:C->bool))
                 ((rhoL:D^2^2->(C->B)->(C->B))
                   (group_mul (general_linear_group f) h
                     (group_mul (general_linear_group f) gm
                       (group_inv (general_linear_group f) h)))) =
                module_trace b (free_module b s) (rhoL gm)) /\
    (!gm h. gm IN group_carrier(general_linear_group f) /\
            h IN group_carrier(general_linear_group f)
            ==> module_trace k
                 (product_module (ring_lines f)
                                 (\x:D^2->bool. ring_module (k:A ring)))
                 ((act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A))
                   (group_mul (general_linear_group f) h
                     (group_mul (general_linear_group f) gm
                       (group_inv (general_linear_group f) h)))) =
                module_trace k
                 (product_module (ring_lines f) (\x. ring_module k))
                 (act gm))`
  (CONJUNCTS_THEN2 (LABEL_TAC "lconj") (LABEL_TAC "pconj")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`b:B ring`; `general_linear_group (f:D ring):(D^2^2)group`;
        `free_module (b:B ring) (s:C->bool)`;
        `rhoL:D^2^2->(C->B)->(C->B)`; `bs:(C->B)->bool`;
        `gm:D^2^2`; `h:D^2^2`] GROUP_CHARACTER_CONJ);
      MP_TAC(ISPECL
       [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
        `product_module (ring_lines f)
                        (\x:D^2->bool. ring_module (k:A ring))`;
        `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`;
        `bp:((D^2->bool)->A)->bool`;
        `gm:D^2^2`; `h:D^2^2`] GROUP_CHARACTER_CONJ)] THEN
    ASM_REWRITE_TAC[group_character];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d gm. ring_unit f d /\ gm IN group_carrier(general_linear_group f)
           ==> module_trace b (free_module b (s:C->bool))
                ((rhoL:D^2^2->(C->B)->(C->B))
                  (ring_matrix_mul f (ring_matrix_scalar f d) gm)) =
               module_trace b (free_module b s) (rhoL gm)`
  (LABEL_TAC "lscal") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN
    X_GEN_TAC `x:C->B` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
     `group_module b (general_linear_group f) (free_module b (s:C->bool))
                   (rhoL:D^2^2->(C->B)->(C->B))`)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`ring_matrix_scalar f (d:D):D^2^2`; `gm:D^2^2`;
                    `x:C->B`] (el 3 (CONJUNCTS th))) THEN
      MP_TAC(SPECL [`gm:D^2^2`; `x:C->B`] (el 1 (CONJUNCTS th)))) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
    USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d gm. ring_unit f d /\ gm IN group_carrier(general_linear_group f)
           ==> module_trace k
                (product_module (ring_lines f)
                                (\x:D^2->bool. ring_module (k:A ring)))
                ((act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A))
                  (ring_matrix_mul f (ring_matrix_scalar f d) gm)) =
               module_trace k
                (product_module (ring_lines f) (\x. ring_module k))
                (act gm)`
  (LABEL_TAC "pscal") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul f (ring_matrix_scalar f d) (gm:D^2^2) IN
      group_carrier(general_linear_group (f:D ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      ALL_TAC] THEN
    USE_THEN "psi" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:D^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul f
              (ring_matrix_mul f (ring_matrix_scalar f d) (gm:D^2^2))) x =
      IMAGE (ring_matrix_vector_mul f gm) (x:D^2->bool)`
     (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`general_linear_group (f:D ring):(D^2^2)group`;
      `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `ring_matrix_scalar f (d:D):D^2^2`; `gm:D^2^2`; `x:D^2->bool`]
     GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    IN_GENERAL_LINEAR_GROUP_SCALAR;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_FIXES_LINES THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group (f:D ring):(D^2^2)group`;
      `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `gm:D^2^2`] GROUP_ACTION_CLOSED) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES; SUBSET;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "plnum" o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  FIRST_ASSUM(LABEL_TAC "plneg" o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
  FIRST_ASSUM(LABEL_TAC "pl0" o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(LABEL_TAC "pl1" o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(LABEL_TAC "pladd" o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> ring_add k
               (pl (module_trace b (free_module b (s:C->bool))
                     ((rhoL:D^2^2->(C->B)->(C->B)) gm)):A)
               (ring_add k (ring_1 k) (ring_1 k)) =
             module_trace k
               (product_module (ring_lines f) (\x:D^2->bool. ring_module k))
               ((act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)) gm)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `?x:D^2->bool.
        x IN ring_lines f /\ IMAGE (ring_matrix_vector_mul f gm) x = x`
  THENL
   [MP_TAC(ISPECL
     [`f:D ring`;
      `\gm:D^2^2.
          ring_add k
            (pl (module_trace b (free_module b (s:C->bool))
                  ((rhoL:D^2^2->(C->B)->(C->B)) gm)):A)
            (ring_add k (ring_1 k) (ring_1 k)) =
          module_trace k
            (product_module (ring_lines f) (\x:D^2->bool. ring_module k))
            ((act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)) gm)`]
     GENERAL_LINEAR_GROUP_2_FIXED_LINE_INDUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`a:D`; `t:D`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE;
                     RING_LINES_2_AFFINE_FIXED_SUM] THEN
        ASM_CASES_TAC `a:D = ring_1 f` THEN ASM_REWRITE_TAC[] THENL
         [ASM_CASES_TAC `t:D = ring_0 f` THEN ASM_REWRITE_TAC[] THENL
           [USE_THEN "card" (SUBST1_TAC o SYM) THEN
            REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
            MATCH_MP_TAC rl1 THEN REWRITE_TAC[RING_OF_NUM];
            ASM_SIMP_TAC[RING_1; rl2]];
          ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD; RING_1]]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "psi" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_sum k (ring_lines f)
     (\x:D^2->bool. if IMAGE (ring_matrix_vector_mul f gm) x = x
                    then ring_1 k else ring_0 (k:A ring)) = ring_0 k`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (ring_lines f) (\x:D^2->bool. ring_0 (k:A ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:D^2->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC
       `~(?x:D^2->bool.
            x IN ring_lines f /\
            IMAGE (ring_matrix_vector_mul f gm) x = x)` THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:D^2->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_SUM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace b (free_module b (s:C->bool))
     ((rhoL:D^2^2->(C->B)->(C->B)) gm) IN ring_carrier b`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `bs:(C->B)->bool` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o check
       (fun th -> free_in `rhoL:D^2^2->(C->B)->(C->B)` (concl th) &&
                  not(is_forall(concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ell" (MP_TAC o SPEC `gm:D^2^2`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:D` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(?x:D^2->bool.
          x IN ring_lines f /\
          IMAGE (ring_matrix_vector_mul f gm) x = x)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_EIGENVALUE_FIXED_LINE THEN
    EXISTS_TAC `c:D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pladd" (fun th -> ASM_SIMP_TAC[th; RING_OF_NUM]) THEN
  USE_THEN "plnum" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1]);;

(* ========================================================================= *)
(* The reduction of a lattice of rank q - 1 without fixed vector of the      *)
(* unipotent matrices and with traces = -2 at the matrices without           *)
(* eigenvalue.                                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The matrices (t 1; 1 0), t in f, have q - 1 fixed lines altogether.       *)
(* ------------------------------------------------------------------------- *)

let RING_LINES_2_WEYL_FIXED_SUM = prove
 (`!(k:A ring) (f:B ring).
        field f /\ FINITE(ring_carrier f)
        ==> ring_sum k (ring_carrier f)
              (\t. ring_sum k (ring_lines f)
                    (\x. if IMAGE (ring_matrix_vector_mul f
                                    (ring_mat2 t (ring_1 f) (ring_1 f)
                                               (ring_0 f))) x = x
                         then ring_1 k else ring_0 k)) =
            ring_of_num k (CARD(ring_carrier f) - 1)`,
  let lemma1 = prove
   (`!(f:A ring) t z.
        field f /\ t IN ring_carrier f /\ z IN ring_carrier f
        ==> ~(ring_add f (ring_mul f t z) (ring_1 f) = ring_0 f /\
              z = ring_0 f)`,
    FIELD_TAC)
  and lemma2 = prove
   (`!(f:A ring) t z.
        field f /\ t IN ring_carrier f /\ z IN ring_carrier f /\
        ~(z = ring_0 f)
        ==> (ring_mul f (ring_add f (ring_mul f t z) (ring_1 f)) (ring_1 f) =
             ring_mul f z z <=>
             t = ring_div f (ring_sub f (ring_mul f z z) (ring_1 f)) z)`,
    FIELD_TAC)
  and lemma3 = prove
   (`!(f:A ring) t.
        field f /\ t IN ring_carrier f
        ==> ~(ring_mul f (ring_add f (ring_mul f t (ring_0 f)) (ring_1 f))
                         (ring_1 f) =
              ring_mul f (ring_0 f) (ring_0 f))`,
    FIELD_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier f)
      (\t. ring_sum k (ring_lines f)
            (\x. if IMAGE (ring_matrix_vector_mul f
                            (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f)))
                          x = x
                 then ring_1 k else ring_0 k)) =
    ring_sum k (ring_carrier f)
      (\t:B. ring_sum k (ring_carrier f)
              (\z:B. if ring_mul f (ring_add f (ring_mul f t z) (ring_1 f))
                                   (ring_1 f) = ring_mul f z z
                     then ring_1 k else ring_0 (k:A ring)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:B ring`;
      `\x:B^2->bool.
           if IMAGE (ring_matrix_vector_mul f
                      (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f))) x = x
           then ring_1 k else ring_0 (k:A ring)`]
     RING_SUM_RING_LINES_2) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_1; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `~(IMAGE (ring_matrix_vector_mul f
                (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f)))
              (ring_vector_line f (ring_vector_basis f 1)) =
        ring_vector_line (f:B ring) (ring_vector_basis f 1))`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ring_vector_basis] THEN
      ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1;
                   RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO] THEN
      MP_TAC(SPEC `t:B` (CONJUNCT1(MATCH_MP RING_VECTOR_LINE_2_DISTINCT
       (ASSUME `field(f:B ring)`)))) THEN
      ASM_REWRITE_TAC[ring_vector_basis];
      ALL_TAC] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_SUM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_VECTOR_LINE_2_EQ THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; lemma1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\(t:B) (z:B).
         if ring_mul f (ring_add f (ring_mul f t z) (ring_1 f)) (ring_1 f) =
            ring_mul f z z
         then ring_1 k else ring_0 (k:A ring)`;
    `ring_carrier (f:B ring)`; `ring_carrier (f:B ring)`]
   RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_1; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier f)
      (\z:B. ring_sum k (ring_carrier f)
              (\t:B. if ring_mul f (ring_add f (ring_mul f t z) (ring_1 f))
                                   (ring_1 f) = ring_mul f z z
                     then ring_1 k else ring_0 (k:A ring))) =
    ring_sum k (ring_carrier f)
      (\z:B. if ~(z = ring_0 f) then ring_1 k else ring_0 (k:A ring))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `z:B = ring_0 f` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `t:B` THEN
      REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[lemma3];
      TRANS_TAC EQ_TRANS
       `ring_sum k (ring_carrier f)
         (\t:B. if t = ring_div f (ring_sub f (ring_mul f z z) (ring_1 f)) z
                then ring_1 k else ring_0 (k:A ring))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[lemma2];
        ASM_SIMP_TAC[RING_SUM_DELTA; RING_DIV; RING_SUB; RING_MUL;
                     RING_1]]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{z:B | z IN ring_carrier f /\ ~(z = ring_0 f)} =
    ring_carrier f DELETE ring_0 f`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CONST; FINITE_DELETE; RING_1; CARD_DELETE; RING_0;
               RING_MUL_RID; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Under the hypotheses of the comparison, q + 1 = 0 in k: the traces at the *)
(* matrices (1 t; 0 1) (0 1; 1 0) = (t 1; 1 0) add up to 0, so that by the   *)
(* comparison the number q - 1 of their fixed lines is 2 q in k.             *)
(* ------------------------------------------------------------------------- *)

let GL2_LATTICE_RESIDUE_CHARACTERISTIC = prove
 (`!(b:B ring) (k:A ring) (f:D ring) pl rhoL (s:C->bool).
        integral_domain b /\ ring_char b = 0 /\
        ~(ring_1 k = ring_0 k) /\ ring_homomorphism (b,k) pl /\
        field f /\ FINITE(ring_carrier f) /\
        FINITE s /\ CARD s + 1 = CARD(ring_carrier f) /\
        group_module b (general_linear_group f) (free_module b s) rhoL /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST(free_module b s))
               ==> rhoL (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST(free_module b s)) /\
             (!t. t IN ring_carrier f
                  ==> rhoL (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST(free_module b s))) /\
        (!gm. gm IN group_carrier(general_linear_group f) /\
              ~(?c. c IN ring_carrier f /\
                    ring_add f
                     (ring_sub f (ring_pow f c 2)
                                 (ring_mul f (ring_matrix_trace f gm) c))
                     (ring_matrix_det f gm) = ring_0 f)
              ==> pl (ring_add b
                       (module_trace b (free_module b s) (rhoL gm))
                       (ring_of_num b 2)) = ring_0 k)
        ==> ring_of_num k (CARD(ring_carrier f) + 1) = ring_0 k`,
  let rl = prove
   (`!r (n:A).
        n IN ring_carrier r /\
        ring_add r (ring_0 r)
          (ring_mul r (ring_add r n (ring_1 r))
                      (ring_add r (ring_1 r) (ring_1 r))) = n
        ==> ring_add r (ring_add r n (ring_1 r)) (ring_1 r) = ring_0 r`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(MATCH_MP GL2_LATTICE_CHARACTER_LINES th)) THEN
  DISCH_THEN(LABEL_TAC "cmp") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "card")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix") (K ALL_TAC)))))))))))) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "win") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                 RING_MUL_RZERO; RING_MUL_LID; RING_SUB_LZERO;
                 RING_UNIT_NEG; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> module_trace b (free_module b (s:C->bool))
             ((rhoL:D^2^2->(C->B)->(C->B))
               (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f))) IN
            ring_carrier b`
  (LABEL_TAC "tcar") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `IMAGE (free_module_basis (b:B ring) (s:C->bool)) s` THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE;
                 MODULE_BASIS_FREE_MODULE] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module]) THEN
    USE_THEN "win" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum b (ring_carrier f)
     (\t. module_trace b (free_module b (s:C->bool))
           ((rhoL:D^2^2->(C->B)->(C->B))
             (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 (f:D ring))))) =
    ring_0 b`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`b:B ring`; `f:D ring`; `free_module (b:B ring) (s:C->bool)`;
      `rhoL:D^2^2->(C->B)->(C->B)`;
      `IMAGE (free_module_basis (b:B ring) (s:C->bool)) s`]
     GROUP_MODULE_UNIPOTENT_TRACE_SUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_BASIS_FREE_MODULE] THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f) (ring_0 (f:D ring))`) THEN
    ANTS_TAC THENL
     [USE_THEN "win" MATCH_MP_TAC THEN REWRITE_TAC[RING_0]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID;
                 RING_ADD_RZERO; RING_ADD_LZERO; RING_0; RING_1];
    ALL_TAC] THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier f)
     (\t. (pl:B->A)
           (module_trace b (free_module b (s:C->bool))
             ((rhoL:D^2^2->(C->B)->(C->B))
               (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 (f:D ring)))))) =
    ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\t. module_trace b (free_module b (s:C->bool))
            ((rhoL:D^2^2->(C->B)->(C->B))
              (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 (f:D ring))))`;
      `ring_carrier (f:D ring)`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism (b:B ring,k:A ring) pl`))) THEN
    REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:D ring`] RING_LINES_2_WEYL_FIXED_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier f)
     (\t. ring_sum k (ring_lines f)
           (\x. if IMAGE (ring_matrix_vector_mul f
                           (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f)))
                         x = x
                then ring_1 k else ring_0 k)) =
    ring_sum k (ring_carrier f)
     (\t:D. ring_add k
             ((pl:B->A)
               (module_trace b (free_module b (s:C->bool))
                 ((rhoL:D^2^2->(C->B)->(C->B))
                   (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f)))))
             (ring_add k (ring_1 k) (ring_1 k)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "cmp" MATCH_MP_TAC THEN USE_THEN "win" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\t:D. (pl:B->A)
            (module_trace b (free_module b (s:C->bool))
              ((rhoL:D^2^2->(C->B)->(C->B))
                (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f))))`;
    `\t:D. ring_add k (ring_1 k) (ring_1 (k:A ring))`;
    `ring_carrier (f:D ring)`] RING_SUM_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    SIMP_TAC[RING_ADD; RING_1] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CONST; RING_ADD; RING_1] THEN
  USE_THEN "card" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ADD_SUB; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
  DISCH_TAC THEN MATCH_MP_TAC rl THEN ASM_REWRITE_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of such a lattice is the module of the functions of sum 0   *)
(* on the lines modulo the constants: the characters agree by the            *)
(* comparison and the exact sequences, the heart is absolutely irreducible   *)
(* of the same dimension, so the character criterion and the theorem of      *)
(* Brauer and Nesbitt apply.                                                 *)
(* ------------------------------------------------------------------------- *)

let GL2_LATTICE_REDUCTION_HEART = prove
 (`!(b:B ring) (k:A ring) (f:D ring) pl rhoL (s:C->bool) rb act.
        integral_domain b /\ ring_char b = 0 /\
        field k /\ ring_homomorphism (b,k) pl /\
        field f /\ FINITE(ring_carrier f) /\
        FINITE s /\ CARD s + 1 = CARD(ring_carrier f) /\
        group_module b (general_linear_group f) (free_module b s) rhoL /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST(free_module b s))
               ==> rhoL (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST(free_module b s)) /\
             (!t. t IN ring_carrier f
                  ==> rhoL (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST(free_module b s))) /\
        (!gm. gm IN group_carrier(general_linear_group f) /\
              ~(?c. c IN ring_carrier f /\
                    ring_add f
                     (ring_sub f (ring_pow f c 2)
                                 (ring_mul f (ring_matrix_trace f gm) c))
                     (ring_matrix_det f gm) = ring_0 f)
              ==> pl (ring_add b
                       (module_trace b (free_module b s) (rhoL gm))
                       (ring_of_num b 2)) = ring_0 k) /\
        group_module k (general_linear_group f) (free_module k s) rb /\
        (!gm x. gm IN group_carrier(general_linear_group f) /\
                x IN group_carrier(FST(free_module b s))
                ==> RESTRICTION s (pl o rhoL gm x) =
                    rb gm (RESTRICTION s (pl o x))) /\
        (!gm h. gm IN group_carrier(general_linear_group f)
                ==> act gm h =
                    RESTRICTION (ring_lines f)
                     (\x:D^2->bool.
                        h (IMAGE (ring_matrix_vector_mul f
                                   (ring_matrix_inv f gm)) x)))
        ==> ring_of_num k (CARD(ring_carrier f) + 1) = ring_0 k /\
            ?u. group_module_homomorphism k (general_linear_group f)
                  (free_module k s,
                   permutation_heart_module (ring_lines f) k)
                  (rb,
                   group_quotient_module_action
                    (permutation_augmentation_module (ring_lines f) k)
                    (permutation_constants (ring_lines f) k) act) u /\
                module_isomorphism k
                  (free_module k s,
                   permutation_heart_module (ring_lines f) k) u`,
  let rlc = prove
   (`!r (x:A) y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r x (ring_add r (ring_1 r) (ring_1 r)) =
            ring_add r (ring_add r (ring_1 r) y) (ring_1 r)
            ==> x = y`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "card")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "centre")
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix") (CONJUNCTS_THEN2 (LABEL_TAC "ell")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "compat")
     (LABEL_TAC "actf"))))))))))))))) THEN
  ASSUME_TAC(MATCH_MP FIELD_NONTRIVIAL (ASSUME `field(k:A ring)`)) THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:A ring`; `f:D ring`; `pl:B->A`;
    `rhoL:D^2^2->(C->B)->(C->B)`; `s:C->bool`]
   GL2_LATTICE_RESIDUE_CHARACTERISTIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:A ring`; `f:D ring`; `pl:B->A`;
    `rhoL:D^2^2->(C->B)->(C->B)`; `s:C->bool`]
   GL2_LATTICE_CHARACTER_LINES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cmp")] THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `f:D ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_lines (f:D ring):(D^2->bool)->bool = {})`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `CARD:((D^2->bool)->bool)->num`) THEN
    ASM_REWRITE_TAC[CARD_CLAUSES; ADD_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
    `ring_lines (f:D ring):(D^2->bool)->bool`;
    `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
    `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`]
   PERMUTATION_HEART_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    X_CHOOSE_THEN `bh:(((D^2->bool)->A)->bool)->bool` STRIP_ASSUME_TAC
     (el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`ring_lines (f:D ring):(D^2->bool)->bool`; `k:A ring`]
    PERMUTATION_HEART_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "dimh"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`;
    `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`]
   RING_LINES_HEART_ABSOLUTELY_IRREDUCIBLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 b = ring_0 (b:B ring)) /\
    (!gm. gm IN group_carrier(general_linear_group f)
          ==> module_homomorphism b
               (free_module b (s:C->bool),free_module b s)
               ((rhoL:D^2^2->(C->B)->(C->B)) gm)) /\
    (!gm. gm IN group_carrier(general_linear_group f)
          ==> module_homomorphism k
               (free_module k (s:C->bool),free_module k s)
               ((rb:D^2^2->(C->A)->(C->A)) gm)) /\
    (!gm. gm IN group_carrier(general_linear_group f)
          ==> module_homomorphism k
               (permutation_heart_module (ring_lines (f:D ring)) k,
                permutation_heart_module (ring_lines f) k)
               (group_quotient_module_action
                 (permutation_augmentation_module (ring_lines f) k)
                 (permutation_constants (ring_lines f) k)
                 (act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)) gm))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `integral_domain (b:B ring)` THEN
      SIMP_TAC[integral_domain];
      REPEAT CONJ_TAC THEN
      FIRST_X_ASSUM(fun th ->
        ACCEPT_TAC(CONJUNCT2(CONJUNCT2
          (GEN_REWRITE_RULE I [group_module] th))))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> module_trace k (free_module k (s:C->bool))
               ((rb:D^2^2->(C->A)->(C->A)) gm) =
             module_trace k
               (permutation_heart_module (ring_lines (f:D ring)) k)
               (group_quotient_module_action
                 (permutation_augmentation_module (ring_lines f) k)
                 (permutation_constants (ring_lines f) k)
                 (act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)) gm)`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`b:B ring`; `k:A ring`; `pl:B->A`; `s:C->bool`;
      `(rhoL:D^2^2->(C->B)->(C->B)) gm`;
      `(rb:D^2^2->(C->A)->(C->A)) gm`] FREE_MODULE_TRACE_REDUCTION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cmp" (MP_TAC o SPEC `gm:D^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
      `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`; `gm:D^2^2`]
     PERMUTATION_MODULE_TRACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                      el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
      `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`; `gm:D^2^2`]
     PERMUTATION_AUGMENTATION_TRACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                      el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
      `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)`; `gm:D^2^2`]
     PERMUTATION_HEART_TRACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                      el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC rlc THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_TRACE THEN
      EXISTS_TAC `IMAGE (free_module_basis (b:B ring) (s:C->bool)) s` THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE;
                   MODULE_BASIS_FREE_MODULE];
      MATCH_MP_TAC MODULE_TRACE THEN
      EXISTS_TAC `bh:(((D^2->bool)->A)->bool)->bool` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k (free_module k (s:C->bool)) =
    module_dimension k
     (permutation_heart_module
       (ring_lines (f:D ring):(D^2->bool)->bool) (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_DIMENSION_FREE_MODULE] THEN
    REMOVE_THEN "dimh" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "card" (SUBST1_TAC o SYM) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
    `FST(permutation_heart_module
          (ring_lines (f:D ring):(D^2->bool)->bool) (k:A ring))`;
    `SND(permutation_heart_module
          (ring_lines (f:D ring):(D^2->bool)->bool) (k:A ring))`;
    `group_quotient_module_action
      (permutation_augmentation_module (ring_lines f) k)
      (permutation_constants (ring_lines (f:D ring)) k)
      (act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A))`;
    `FST(free_module (k:A ring) (s:C->bool))`;
    `SND(free_module (k:A ring) (s:C->bool))`;
    `rb:D^2^2->(C->A)->(C->A)`]
   ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_CHARACTER) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; group_character];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
    `FST(free_module (k:A ring) (s:C->bool))`;
    `SND(free_module (k:A ring) (s:C->bool))`;
    `rb:D^2^2->(C->A)->(C->A)`;
    `FST(permutation_heart_module
          (ring_lines (f:D ring):(D^2->bool)->bool) (k:A ring))`;
    `SND(permutation_heart_module
          (ring_lines (f:D ring):(D^2->bool)->bool) (k:A ring))`;
    `group_quotient_module_action
      (permutation_augmentation_module (ring_lines f) k)
      (permutation_constants (ring_lines (f:D ring)) k)
      (act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A))`]
   BRAUER_NESBITT_ABSOLUTELY_IRREDUCIBLE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; group_character] THEN
  UNDISCH_TAC
   `absolutely_irreducible_group_module k (general_linear_group f)
     (permutation_heart_module
       (ring_lines (f:D ring):(D^2->bool)->bool) (k:A ring))
     (group_quotient_module_action
       (permutation_augmentation_module (ring_lines f) k)
       (permutation_constants (ring_lines f) k)
       (act:D^2^2->((D^2->bool)->A)->((D^2->bool)->A)))` THEN
  REWRITE_TAC[absolutely_irreducible_group_module] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* The same for GL2(F_q), q prime, and the heart of the functions on         *)
(* cuspidal_projline q: a lattice of rank q - 1 over an integral domain b of *)
(* characteristic 0 with residue map pl : b -> k whose kernel is the set of  *)
(* nonunits.                                                                 *)
(* ========================================================================= *)

let GL2_CUSPIDAL_LATTICE_REDUCTION = prove
 (`!q (b:B ring) (k:A ring) pl rhoL rb.
        prime q /\ integral_domain b /\ ring_char b = 0 /\
        ring_epimorphism (b,k) pl /\
        ring_kernel (b,k) pl = {a | a IN ring_carrier b /\ ~ring_unit b a} /\
        group_module b (general_linear_group (integer_mod_ring q))
          (free_module b {i:num | i < q - 1}) rhoL /\
        (!c x. ring_unit (integer_mod_ring q) c /\
               x IN group_carrier(FST(free_module b {i:num | i < q - 1}))
               ==> rhoL (ring_mat2 c (ring_0 (integer_mod_ring q))
                                     (ring_0 (integer_mod_ring q)) c) x =
                   x) /\
        (!x. x IN group_carrier(FST(free_module b {i:num | i < q - 1})) /\
             (!t. t IN ring_carrier (integer_mod_ring q)
                  ==> rhoL (ring_mat2 (ring_1 (integer_mod_ring q)) t
                                      (ring_0 (integer_mod_ring q))
                                      (ring_1 (integer_mod_ring q))) x = x)
             ==> x = group_id(FST(free_module b {i:num | i < q - 1}))) /\
        (!gm. gm IN group_carrier(general_linear_group (integer_mod_ring q)) /\
              ~(?c. c IN ring_carrier (integer_mod_ring q) /\
                    ring_add (integer_mod_ring q)
                     (ring_sub (integer_mod_ring q)
                       (ring_pow (integer_mod_ring q) c 2)
                       (ring_mul (integer_mod_ring q)
                         (ring_matrix_trace (integer_mod_ring q) gm) c))
                     (ring_matrix_det (integer_mod_ring q) gm) =
                    ring_0 (integer_mod_ring q))
              ==> ring_add b
                    (module_trace b (free_module b {i:num | i < q - 1})
                                  (rhoL gm))
                    (ring_of_num b 2) IN ring_kernel (b,k) pl) /\
        group_module k (general_linear_group (integer_mod_ring q))
          (free_module k {i:num | i < q - 1}) rb /\
        (!gm x. gm IN
                group_carrier(general_linear_group (integer_mod_ring q)) /\
                x IN group_carrier(FST(free_module b {i:num | i < q - 1}))
                ==> RESTRICTION {i:num | i < q - 1} (pl o rhoL gm x) =
                    rb gm (RESTRICTION {i:num | i < q - 1} (pl o x)))
        ==> ring_char k divides q + 1 /\
            ?f. group_module_homomorphism k
                  (general_linear_group (integer_mod_ring q))
                  (free_module k {i:num | i < q - 1},
                   permutation_heart_module (cuspidal_projline q) k)
                  (rb,
                   group_quotient_module_action
                    (permutation_augmentation_module (cuspidal_projline q) k)
                    (permutation_constants (cuspidal_projline q) k)
                    (cuspidal_ind q k)) f /\
                module_isomorphism k
                  (free_module k {i:num | i < q - 1},
                   permutation_heart_module (cuspidal_projline q) k) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "centre") (CONJUNCTS_THEN2
   (LABEL_TAC "nofix") (CONJUNCTS_THEN2 (LABEL_TAC "tracecl")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "compat"))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`b:B ring`; `k:A ring`; `pl:B->A`]
    RING_EPIMORPHISM_NONUNITS_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(integer_mod_ring q)) = q /\ q - 1 + 1 = q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_INTEGER_MOD_RING] THEN
    UNDISCH_TAC `~(q = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:A ring`; `integer_mod_ring q`; `pl:B->A`;
    `rhoL:int^2^2->(num->B)->(num->B)`; `{i:num | i < q - 1}`;
    `rb:int^2^2->(num->A)->(num->A)`; `cuspidal_ind q (k:A ring)`]
   GL2_LATTICE_REDUCTION_HEART) THEN
  REWRITE_TAC[GSYM CUSPIDAL_PROJLINE_RING_LINES] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                    FINITE_NUMSEG_LT; CARD_NUMSEG_LT; cuspidal_ind] THEN
    X_GEN_TAC `gm:int^2^2` THEN
    DISCH_THEN(fun th -> USE_THEN "tracecl" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM];
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction maps: an isomorphism u0 of group modules from the reduction of  *)
(* a free module over a local principal ideal domain b onto a module N over  *)
(* the residue field, composed with the residue map, is a surjective         *)
(* semilinear equivariant map whose kernel consists of the multiples a z     *)
(* with a in the maximal ideal.                                              *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_RESIDUE_MAP_COMPOSE = prove
 (`!(b:B ring) (k:A ring) pl (G:K group) (s:C->bool) rhoL rb
    (N:D group#(A->D->D)) act' u0.
        PID b /\ ring_epimorphism (b,k) pl /\
        ring_kernel (b,k) pl = {a | a IN ring_carrier b /\ ~ring_unit b a} /\
        FINITE s /\
        (!gm x. gm IN group_carrier G /\
                x IN group_carrier(FST(free_module b s))
                ==> RESTRICTION s (pl o rhoL gm x) =
                    rb gm (RESTRICTION s (pl o x))) /\
        group_module_homomorphism k G (free_module k s,N) (rb,act') u0 /\
        module_isomorphism k (free_module k s,N) u0
        ==> group_homomorphism (FST(free_module b s),FST N)
              (\y. u0 (RESTRICTION s (pl o y))) /\
            IMAGE (\y. u0 (RESTRICTION s (pl o y)))
                  (group_carrier(FST(free_module b s))) =
            group_carrier(FST N) /\
            (!a y. a IN ring_carrier b /\
                   y IN group_carrier(FST(free_module b s))
                   ==> u0 (RESTRICTION s (pl o SND(free_module b s) a y)) =
                       SND N (pl a) (u0 (RESTRICTION s (pl o y)))) /\
            (!gm y. gm IN group_carrier G /\
                    y IN group_carrier(FST(free_module b s))
                    ==> u0 (RESTRICTION s (pl o rhoL gm y)) =
                        act' gm (u0 (RESTRICTION s (pl o y)))) /\
            (!y. y IN group_carrier(FST(free_module b s))
                 ==> (u0 (RESTRICTION s (pl o y)) = group_id(FST N) <=>
                      ?a z. a IN ring_kernel (b,k) pl /\
                            z IN group_carrier(FST(free_module b s)) /\
                            y = SND(free_module b s) a z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "compat") (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "equi") o
      GEN_REWRITE_RULE I [group_module_homomorphism])
     ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  MP_TAC(ISPECL [`b:B ring`; `k:A ring`; `pl:B->A`; `s:C->bool`]
    FREE_MODULE_RESIDUE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_RING_KERNEL) THEN
  USE_THEN "ker" MP_TAC THEN
  ABBREV_TAC `jb = {a:B | a IN ring_carrier b /\ ~ring_unit b a}` THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN LABEL_TAC "ker" th) THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2
   (LABEL_TAC "e2") (CONJUNCTS_THEN2 (LABEL_TAC "e3") (LABEL_TAC "e4")))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u0hom") (CONJUNCTS_THEN2
   (LABEL_TAC "u0im") MP_TAC)) THEN
  USE_THEN "u0hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(free_module (k:A ring) (s:C->bool)))
          ==> ((u0:(C->A)->D) x = group_id(FST(N:D group#(A->D->D))) <=>
               x = group_id(FST(free_module k s)))`
    (LABEL_TAC "u0ker") THENL
     [MP_TAC th THEN MESON_TAC[GROUP_ID]; ALL_TAC]) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module b s))
        ==> RESTRICTION s ((pl:B->A) o y) IN
            group_carrier(FST(free_module (k:A ring) (s:C->bool)))`
  (LABEL_TAC "redin") THENL
   [X_GEN_TAC `y:C->B` THEN DISCH_TAC THEN
    USE_THEN "e2" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `y:C->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u0:(C->A)->D) o (\x:C->B. RESTRICTION s ((pl:B->A) o x)) =
    (\y. u0 (RESTRICTION s (pl o y)))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`FST(free_module (b:B ring) (s:C->bool))`;
      `FST(free_module (k:A ring) (s:C->bool))`;
      `FST(N:D group#(A->D->D))`;
      `\x:C->B. RESTRICTION s ((pl:B->A) o x)`; `u0:(C->A)->D`]
     GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "u0im" (SUBST1_TAC o SYM) THEN
    USE_THEN "e2" (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[GSYM IMAGE_o];
    MAP_EVERY X_GEN_TAC [`a:B`; `y:C->B`] THEN STRIP_TAC THEN
    USE_THEN "e3" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[];
      USE_THEN "redin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`gm:K`; `y:C->B`] THEN STRIP_TAC THEN
    USE_THEN "compat" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `y:C->B` THEN DISCH_TAC THEN
  USE_THEN "u0ker" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "e4" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN `?w0:B. w0 IN ring_carrier b /\ ideal_generated b {w0} = jb`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM principal_ideal] THEN
    UNDISCH_TAC `PID(b:B ring)` THEN REWRITE_TAC[PID] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:B ring`; `s:C->bool`] MODULE_FREE_MODULE) THEN
  DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`b:B ring`; `FST(free_module (b:B ring) (s:C->bool))`;
      `SND(free_module (b:B ring) (s:C->bool))`; `jb:B->bool`;
      `group_carrier(FST(free_module (b:B ring) (s:C->bool)))`;
      `IMAGE (SND(free_module (b:B ring) (s:C->bool)) w0)
             (group_carrier(FST(free_module b s)))`]
     MODULE_IDEAL_PRODUCT_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`b:B ring`; `FST(free_module (b:B ring) (s:C->bool))`;
          `SND(free_module (b:B ring) (s:C->bool))`; `w0:B`]
         SUBMODULE_IMAGE_SMUL) THEN
        ASM_REWRITE_TAC[PAIR];
        MAP_EVERY X_GEN_TAC [`a:B`; `x:C->B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check
         (fun th -> is_eq(concl th) && rand(concl th) = `jb:B->bool` &&
                    not(is_abs(lhand(concl th))))) THEN
        ASM_SIMP_TAC[IDEAL_GENERATED_SING_ALT] THEN
        REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `SND(free_module (b:B ring) (s:C->bool)) c x` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
           [`b:B ring`; `FST(free_module (b:B ring) (s:C->bool))`;
            `SND(free_module (b:B ring) (s:C->bool))`] MODULE_MUL_SMUL);
          MP_TAC(ISPECL
           [`b:B ring`; `FST(free_module (b:B ring) (s:C->bool))`;
            `SND(free_module (b:B ring) (s:C->bool))`] MODULE_SMUL)] THEN
        ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:C->B`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:C->B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`w0:B`; `z:C->B`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && rand(concl th) = `jb:B->bool` &&
                not(is_abs(lhand(concl th))))) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `z:C->B`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`b:B ring`; `FST(free_module (b:B ring) (s:C->bool))`;
      `SND(free_module (b:B ring) (s:C->bool))`; `jb:B->bool`;
      `group_carrier(FST(free_module (b:B ring) (s:C->bool)))`;
      `a:B`; `z:C->B`] MODULE_IDEAL_PRODUCT_INC) THEN
    ASM_REWRITE_TAC[PAIR]]);;

(* ------------------------------------------------------------------------- *)
(* The same with a reduction map u from the lattice onto the heart, for a    *)
(* local principal ideal domain b with maximal ideal jb = kernel of pl.      *)
(* ------------------------------------------------------------------------- *)

let GL2_CUSPIDAL_LATTICE_REDUCTION_MAP = prove
 (`!q (b:B ring) jb (k:A ring) pl rhoL.
        prime q /\ PID b /\ local_ring b /\ maximal_ideal b jb /\
        ring_char b = 0 /\
        ring_epimorphism (b,k) pl /\ ring_kernel (b,k) pl = jb /\
        group_module b (general_linear_group (integer_mod_ring q))
          (free_module b {i:num | i < q - 1}) rhoL /\
        (!c x. ring_unit (integer_mod_ring q) c /\
               x IN group_carrier(FST(free_module b {i:num | i < q - 1}))
               ==> rhoL (ring_mat2 c (ring_0 (integer_mod_ring q))
                                     (ring_0 (integer_mod_ring q)) c) x =
                   x) /\
        (!x. x IN group_carrier(FST(free_module b {i:num | i < q - 1})) /\
             (!t. t IN ring_carrier (integer_mod_ring q)
                  ==> rhoL (ring_mat2 (ring_1 (integer_mod_ring q)) t
                                      (ring_0 (integer_mod_ring q))
                                      (ring_1 (integer_mod_ring q))) x = x)
             ==> x = group_id(FST(free_module b {i:num | i < q - 1}))) /\
        (!gm. gm IN group_carrier(general_linear_group (integer_mod_ring q)) /\
              ~(?c. c IN ring_carrier (integer_mod_ring q) /\
                    ring_add (integer_mod_ring q)
                     (ring_sub (integer_mod_ring q)
                       (ring_pow (integer_mod_ring q) c 2)
                       (ring_mul (integer_mod_ring q)
                         (ring_matrix_trace (integer_mod_ring q) gm) c))
                     (ring_matrix_det (integer_mod_ring q) gm) =
                    ring_0 (integer_mod_ring q))
              ==> ring_add b
                    (module_trace b (free_module b {i:num | i < q - 1})
                                  (rhoL gm))
                    (ring_of_num b 2) IN jb)
        ==> ring_char k divides q + 1 /\
            ?u. group_homomorphism
                  (FST(free_module b {i:num | i < q - 1}),
                   FST(permutation_heart_module (cuspidal_projline q) k)) u /\
                IMAGE u
                  (group_carrier(FST(free_module b {i:num | i < q - 1}))) =
                group_carrier
                  (FST(permutation_heart_module (cuspidal_projline q) k)) /\
                (!a y. a IN ring_carrier b /\
                       y IN group_carrier
                             (FST(free_module b {i:num | i < q - 1}))
                       ==> u (SND(free_module b {i:num | i < q - 1}) a y) =
                           SND(permutation_heart_module (cuspidal_projline q)
                                                        k) (pl a) (u y)) /\
                (!s y. s IN group_carrier
                             (general_linear_group (integer_mod_ring q)) /\
                       y IN group_carrier
                             (FST(free_module b {i:num | i < q - 1}))
                       ==> u (rhoL s y) =
                           group_quotient_module_action
                            (permutation_augmentation_module
                              (cuspidal_projline q) k)
                            (permutation_constants (cuspidal_projline q) k)
                            (cuspidal_ind q k) s (u y)) /\
                (!y. y IN group_carrier
                           (FST(free_module b {i:num | i < q - 1}))
                     ==> (u y =
                          group_id
                           (FST(permutation_heart_module (cuspidal_projline q)
                                                         k)) <=>
                          ?a z. a IN ring_kernel (b,k) pl /\
                                z IN
                                group_carrier
                                 (FST(free_module b {i:num | i < q - 1})) /\
                                y = SND(free_module b {i:num | i < q - 1})
                                       a z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "centre") (CONJUNCTS_THEN2
   (LABEL_TAC "nofix" o EQT_INTRO) (LABEL_TAC "tracecl"))))))))))) THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:A ring`; `pl:B->A`;
    `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `{i:num | i < q - 1}`; `rhoL:int^2^2->(num->B)->(num->B)`]
   FREE_MODULE_RESIDUAL_GROUP_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rb:int^2^2->(num->A)->(num->A)`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "compat"))) THEN
  MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `k:A ring`; `pl:B->A`;
    `rhoL:int^2^2->(num->B)->(num->B)`;
    `rb:int^2^2->(num->A)->(num->A)`] GL2_CUSPIDAL_LATTICE_REDUCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u0:(num->A)->((int^2->bool)->A)->bool`
     STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:A ring`; `pl:B->A`;
    `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `{i:num | i < q - 1}`; `rhoL:int^2^2->(num->B)->(num->B)`;
    `rb:int^2^2->(num->A)->(num->A)`;
    `permutation_heart_module (cuspidal_projline q) (k:A ring)`;
    `group_quotient_module_action
      (permutation_augmentation_module (cuspidal_projline q) k)
      (permutation_constants (cuspidal_projline q) k)
      (cuspidal_ind q (k:A ring))`;
    `u0:(num->A)->((int^2->bool)->A)->bool`]
   FREE_MODULE_RESIDUE_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC
     `\y:num->B. (u0:(num->A)->((int^2->bool)->A)->bool)
                   (RESTRICTION {i:num | i < q - 1} ((pl:B->A) o y))` THEN
    REWRITE_TAC[] THEN MP_TAC th THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := gl2_projective_line_saved_interface;;
type_invention_error := gl2_projective_line_saved_invention;;
