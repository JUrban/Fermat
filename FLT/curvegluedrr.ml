(* ========================================================================= *)
(* Riemann-Roch dimension of the glued space of a semistable covering.       *)
(* For a semistable covering of a curve l over an algebraically closed field *)
(* k with a valuation ring v (component charts with residue curves fb i, i < *)
(* n, all of whose places have degree 1, annuli e < m attached at the nodes  *)
(* xs e and xt e, every node an end of exactly one edge) and a divisor D     *)
(* supported on the charts whose restrictions Dbar i have degree at least 2  *)
(* g_i - 1 + #nodes i, the space G of tuples g with g i in L(Dbar i) whose   *)
(* residues at the two ends of each edge agree has N = dim L(D) elements b j *)
(* that span G over v through the residue maps s i and are independent       *)
(* modulo the maximal ideal of v                                             *)
(* (CURVE_SEMISTABLE_COVERING_GLUED_RIEMANN_ROCH_DIMENSION). Route: an       *)
(* adapted basis of each L(Dbar i) (delta functions at the nodes and a basis *)
(* of L(Dbar i - nodes)), glued along the edges and indexed by j < N; the    *)
(* count m + sum_i (deg Dbar i + 1 - g_i - #nodes i) = deg D + 1 - g = N     *)
(* uses Riemann-Roch on each component and on the curve, the genus formula g *)
(* + n = sum_i g_i + m + 1 and sum_i #nodes i = 2 m. No new constants.       *)
(* Second theorem: if the components are discs over their residue places     *)
(* (the disc clause) and the genus formula holds, the dual graph is          *)
(* connected: every proper nonempty set S of components is left by an edge.  *)
(* Third theorem: with all widths 1 and an integer potential pot on the      *)
(* components, the graded glued space G (g i in the space of Dbar i plus     *)
(* the pot-twist of the nodes, the twisted residues agreeing at the two      *)
(* ends of each edge) has the same dimension statement                       *)
(* (CURVE_SEMISTABLE_COVERING_GRADED_GLUED_RIEMANN_ROCH_DIMENSION). The      *)
(* helpers shared by the first and third theorems are the CURVE_GLUED_RR_    *)
(* theorems.                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 14 theorems of this file is kept.    *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/curveweil.ml";;
needs "FLT/curvemultidegree.ml";;

(* The residue curve of a regular prolongation: fb is a field, the constant  *)
(* field subfield_generated fb (IMAGE s v) is algebraically closed and has   *)
(* carrier IMAGE s v (used by both theorems below).                          *)
let REGULAR_PROLONGATION_RESIDUE_FIELD_FACTS = prove
 (`!k l (h:A->B) v (fb:C ring) (s:A->C) w (r:B->C).
     field_extension (k,l) h /\ algebraically_closed_field k /\
     valuation_subring k v /\ regular_prolongation (k,l) h v (fb,s) (w,r) /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I
     ==> field fb /\
         field_extension (subfield_generated fb (IMAGE s v),fb) I /\
         algebraically_closed_field (subfield_generated fb (IMAGE s v)) /\
         ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ac vs rp fg" THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  (LABEL_TAC "rfe") THENL
   [USE_THEN "fg" (ACCEPT_TAC o MATCH_MP
       FINITELY_GENERATED_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  SUBGOAL_THEN `field (fb:C ring)` (LABEL_TAC "ff") THENL
   [USE_THEN "rfe" MP_TAC THEN
       REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "sin s1 sops sz"] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` (LABEL_TAC "vsub") THENL
   [USE_THEN "vs" MP_TAC THEN MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,fb) (s:A->C)`
   (LABEL_TAC "hs") THENL
   [REWRITE_TAC[ring_homomorphism] THEN
    USE_THEN "vsub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    SUBGOAL_THEN `ring_0 k IN (v:A->bool)` (LABEL_TAC "v0") THENL
     [USE_THEN "vsub" (fun th -> MESON_TAC[th; IN_SUBRING_0]); ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C) (ring_0 k) = ring_0 fb` (LABEL_TAC "s00") THENL
     [USE_THEN "sz" (fun th -> REWRITE_TAC[MP (SPEC `ring_0 k:A` th)
        (ASSUME `ring_0 k IN (v:A->bool)`)]);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      USE_THEN "sin" (fun th -> REWRITE_TAC[MP (SPEC `a:A` th) (ASSUME
          `(a:A) IN v`)]);
      USE_THEN "s00" ACCEPT_TAC;
      USE_THEN "s1" ACCEPT_TAC;
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      USE_THEN "sin" (STRIP_ASSUME_TAC o (fun th -> MP (SPEC `a:A` th)
          (ASSUME `(a:A) IN v`))) THEN
      USE_THEN "sops" (MP_TAC o (fun th -> MP (SPECL [`ring_0 k:A`; `a:A`] th)
        (CONJ (ASSUME `ring_0 k IN (v:A->bool)`) (ASSUME `(a:A) IN v`)))) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      USE_THEN "s00" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[RING_SUB_LZERO; ASSUME `(a:A) IN ring_carrier k`;
               ASSUME `(s:A->C) a IN ring_carrier fb`];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      USE_THEN "sops" (fun th -> REWRITE_TAC[MP (SPECL [`a:A`; `b:A`] th)
        (CONJ (ASSUME `(a:A) IN v`) (ASSUME `(b:A) IN v`))]);
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      USE_THEN "sops" (fun th -> REWRITE_TAC[MP (SPECL [`a:A`; `b:A`] th)
        (CONJ (ASSUME `(a:A) IN v`) (ASSUME `(b:A) IN v`))])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`]
        REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[]);;
