(* ========================================================================= *)
(* Orthogonality of ALL finite translates of two members of class spaces     *)
(* from that of the translates that are integral outside the bad primes      *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(*   RS_MEMBER_HECKE_EXPLICIT  the Hecke equation of a member of a class     *)
(*       space at a prime P outside its bad set, with the explicit           *)
(*       representatives [pu e; 0 1] (e in a residue system c modulo an      *)
(*       irreducible pu of the completion at P) and [1 0; 0 pu], embedded    *)
(*       at P; c has N(P) elements.                                          *)
(*   RS_ORTH_TRANSLATES        two members x1, x2 (central characters of     *)
(*       modulus 1 that agree on the ideles) whose right translates by       *)
(*       finite elements that are integral units outside s1 UNION s2 are     *)
(*       orthogonal for the weighted pairing on a slab fundamental domain:   *)
(*       then ALL right translates by finite elements are orthogonal, and    *)
(*       the integrand of the pairing of two translates is integrable.       *)
(*                                                                           *)
(* Route. Write C(c) for the weighted pairing                                *)
(* spectrum_pairing k s0 (&1) of the right translate of x1 by c with x2.     *)
(*  (1) A right translate of a member by an element of GL2 of the adeles is  *)
(*      continuous, left invariant under GL2(k), has the central character   *)
(*      and is square integrable on the slab: the last is a conclusion of    *)
(*      RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION        *)
(*      (FLT/spectralcuspops.ml), which also gives the adjoint formula.      *)
(*  (2) C(c w) = C(c) for w in U1 and C(w c) = C(c) for w in U2 (the idele   *)
(*      norm of the determinant is 1 on a level); the centre rule and the    *)
(*      Hecke equation of x1 at a prime P outside s1 pass to C by linearity  *)
(*      of the integral.                                                     *)
(*  (3) For c with component 1 at a prime P outside s1 UNION s2 the function *)
(*      m |-> C(c * emb_P m) on GL2 of the completion at P is invariant on   *)
(*      both sides under the integral units, has a central rule at the       *)
(*      scalar uniformizer and satisfies the Hecke rule. Such a function     *)
(*      vanishes as soon as it vanishes at 1 (recursion on diag(p^n,1) and   *)
(*      the Cartan decomposition: GL2_BIINVARIANT_HECKE_EIGENFUNCTION_EQ_0). *)
(*  (4) Induction on the number of primes outside s1 UNION s2 at which c is  *)
(*      not an integral unit (finitely many), splitting off one component    *)
(*      at a time: C(c) = 0 for all finite c.                                *)
(*  (5) Two translates: the adjoint formula with the inverse of g2.          *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 50 theorems of this file are kept.  *)

let cbd_rs_orthtranslates_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/adelicheckecoset.ml";;
type_invention_error := true;;

let cbd_rs_orthtranslates_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations of three types, for this file only (removed at its end):    *)
(* the adeles of k, the finite adeles, and the elements of the fraction      *)
(* field of the completion of the integers of k at a prime.                  *)

new_type_abbrev("rso_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rso_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("rso_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* A function f on a group with f(z x) = b * f x for all x: if f y = 0 then  *)
(* f vanishes at z^n y for every INTEGER n (for                              *)
(* b = 0 the function vanishes identically, otherwise b^n can be divided     *)
(* out).                                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_ZPOW_LEFT_EIGENFUNCTION_EQ_0 = prove
 (`!(G:A group) (f:A->complex) z b y.
        z IN group_carrier G /\ y IN group_carrier G /\
        (!x. x IN group_carrier G ==> f(group_mul G z x) = b * f x) /\
        f y = Cx(&0)
        ==> !n. f(group_mul G (group_zpow G z n) y) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `b = Cx(&0)` THENL
   [SUBGOAL_THEN `!x:A. x IN group_carrier G ==> (f:A->complex) x = Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `x:A = group_mul G z (group_mul G (group_inv G z) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; COMPLEX_MUL_LZERO]];
      GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x:A. x IN group_carrier G
            ==> (f:A->complex)(group_mul G (group_pow G z n) x) =
                b pow n * f x`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[group_pow; complex_pow] THEN
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID; COMPLEX_MUL_LID];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_MUL] THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_INT_CASES] THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THEN CONJ_TAC THEN X_GEN_TAC `m:num` THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`m:num`; `group_mul G (group_inv G (group_pow G z m)) (y:A)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GROUP_MUL_ASSOC;
                 GROUP_MUL_RINV; GROUP_MUL_LID] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The powers of the diagonal matrices diag(x,1) and diag(1,x) in GL_2       *)
(* (top-level copies of two local lemmas of                                  *)
(* GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW, FLT/localgl2.ml).                *)
(* ------------------------------------------------------------------------- *)

let GL2_DIAG_GROUP_POW = prove
 (`(!(k:B ring) x n.
        x IN ring_carrier k
        ==> group_pow (general_linear_group k)
              (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) n =
            ring_mat2 (ring_pow k x n) (ring_0 k) (ring_0 k) (ring_1 k)) /\
   (!(k:B ring) x n.
        x IN ring_carrier k
        ==> group_pow (general_linear_group k)
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) n =
            ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k x n))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                  ring_pow] THEN
  LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The operations of the general linear group as matrix operations (the      *)
(* last three clauses of GENERAL_LINEAR_GROUP, as rewrite rules that leave   *)
(* the carrier alone).                                                       *)
(* ------------------------------------------------------------------------- *)

let RSO_GL_MUL = prove
 (`!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
              ring_matrix_mul r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let RSO_GL_ID = prove
 (`!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
              ring_matrix_1 r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* The integral depends on the values on the carrier only (the second half   *)
(* of MEASURE_INTEGRAL_EQ_ON, FLT/haarmeasure.ml, as a rule).                *)

let RSO_INTEGRAL_EQ_ON = prove
 (`!m (u:A->real^N) v.
        (!x. x IN measure_carrier m ==> u x = v x)
        ==> measure_integral m u = measure_integral m v`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

(* ------------------------------------------------------------------------- *)
(* Spherical functions                                                       *)
(* on GL_2 of the fraction field k of a ring r with an element p whose       *)
(* image is invertible: a function f on GL_2(k) that is invariant on both    *)
(* sides under K = the image of GL_2(r), satisfies f(x * diag(p,p)) =        *)
(* b * f x and the Hecke equation                                            *)
(*   sum over y in c of f(x * [p y; 0 1]) + f(x * diag(1,p)) = a * f x       *)
(* for a nonempty finite set c of elements of r, and vanishes at 1,          *)
(* vanishes at diag(p^n,1) and at diag(1,p^n) for all n (recursion on n:    *)
(* the n-th equation reads CARD c * f(diag(p^(n+1),1)) +                     *)
(* b * f(diag(p^(n-1),1)) = a * f(diag(p^n,1)), and (CARD c + 1) *           *)
(* f(diag(p,1)) = a * f 1 for n = 0; diag(1,u) is conjugate to diag(u,1)     *)
(* by the swap matrix, which is in K).                                       *)
(* ------------------------------------------------------------------------- *)

let GL2_HECKE_EIGENFUNCTION_DIAG_EQ_0 = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool)
    (f:B^2^2->complex) a b.
        field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE c /\ ~(c = {}) /\ c SUBSET ring_carrier r /\
        (!x y. x IN group_carrier(general_linear_group k) /\
               y IN IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))
               ==> f(ring_matrix_mul k x y) = f x /\
                   f(ring_matrix_mul k y x) = f x) /\
        (!x. x IN group_carrier(general_linear_group k)
             ==> f(ring_matrix_mul k x
                    (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))) =
                 b * f x) /\
        (!x. x IN group_carrier(general_linear_group k)
             ==> vsum c (\y. f(ring_matrix_mul k x
                               (ring_mat2 (h p) (h y) (ring_0 k)
                                          (ring_1 k)))) +
                 f(ring_matrix_mul k x
                    (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))) =
                 a * f x) /\
        f(ring_matrix_1 k) = Cx(&0)
        ==> !n. f(ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                            (ring_1 k)) = Cx(&0) /\
                f(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                            (ring_pow k (h p) n)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["fof"; "irr"; "fin"; "ne"; "cs"; "inv"; "cen"; "hk"; "f1"]
         (CONJUNCTS th))) THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" MP_TAC THEN SIMP_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!t:A. t IN ring_carrier r ==> (h:A->B) t IN ring_carrier k`
  (LABEL_TAC "hc") THENL
   [UNDISCH_TAC `ring_homomorphism(r,k) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 r) = ring_0 k /\ h(ring_1 r) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_0;
                 ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(c:A->bool) = 0)` (LABEL_TAC "cne") THENL
   [ASM_SIMP_TAC[CARD_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_mat2 (ring_pow k ((h:A->B) p) n) (ring_0 k) (ring_0 k)
                  (ring_1 k) IN group_carrier(general_linear_group k)`
  (LABEL_TAC "dn") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
    ASM_SIMP_TAC[RING_UNIT_POW; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n y:A. y IN ring_carrier r
            ==> ring_mat2 (ring_1 k)
                  (ring_mul k (ring_pow k ((h:A->B) p) n) (h y))
                  (ring_0 k) (ring_1 k) IN
                IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r:(A^2^2)group))`
  (LABEL_TAC "uni") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `ring_mat2 (ring_1 r) (ring_mul r (ring_pow r p n) (y:A))
                (ring_0 r) (ring_1 r)` THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                RING_UNIT_1; RING_MAT2_EQ] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_MUL]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. ring_unit k u
          ==> (f:B^2^2->complex)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) u) =
              f(ring_mat2 u (ring_0 k) (ring_0 k) (ring_1 k))`
  (LABEL_TAC "cj") THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) IN
      IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group r:(A^2^2)group)) /\
      ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) IN
      group_carrier(general_linear_group k:(B^2^2)group) /\
      ring_mat2 (u:B) (ring_0 k) (ring_0 k) (ring_1 k) IN
      group_carrier(general_linear_group k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GL2_SWAP_INVOLUTIONS;
                  IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
      ASM_REWRITE_TAC[RING_UNIT_1; RING_0; IN_IMAGE] THEN
      EXISTS_TAC
       `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2` THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; GL2_SWAP_INVOLUTIONS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (u:B) =
      ring_matrix_mul k
       (ring_matrix_mul k
         (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))
         (ring_mat2 u (ring_0 k) (ring_0 k) (ring_1 k)))
       (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))`
    SUBST1_TAC THENL
     [LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      ALL_TAC] THEN
    USE_THEN "inv" (MP_TAC o SPECL
     [`ring_matrix_mul k
        (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))
        (ring_mat2 (u:B) (ring_0 k) (ring_0 k) (ring_1 k))`;
      `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "inv" (MP_TAC o SPECL
     [`ring_mat2 (u:B) (ring_0 k) (ring_0 k) (ring_1 k)`;
      `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. Cx(&(CARD(c:A->bool))) *
        f(ring_mat2 (ring_pow k ((h:A->B) p) (SUC n)) (ring_0 k) (ring_0 k)
                    (ring_1 k):B^2^2) +
        f(ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k) (h p)) =
        a * f(ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                        (ring_1 k))`
  (LABEL_TAC "h1") THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `ring_pow k ((h:A->B) p) n IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    USE_THEN "hk" (MP_TAC o SPEC
     `ring_mat2 (ring_pow k ((h:A->B) p) n) (ring_0 k) (ring_0 k)
                (ring_1 k):B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN BINOP_TAC THENL
     [CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `vsum (c:A->bool)
         (\y. (f:B^2^2->complex)
               (ring_mat2 (ring_pow k ((h:A->B) p) (SUC n)) (ring_0 k)
                          (ring_0 k) (ring_1 k)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
         [USE_THEN "cs" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(h:A->B) y IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_mul k
           (ring_mat2 (ring_pow k ((h:A->B) p) n) (ring_0 k) (ring_0 k)
                      (ring_1 k))
           (ring_mat2 (h p) (h(y:A)) (ring_0 k) (ring_1 k)) =
          ring_matrix_mul k
           (ring_mat2 (ring_1 k) (ring_mul k (ring_pow k (h p) n) (h y))
                      (ring_0 k) (ring_1 k))
           (ring_mat2 (ring_pow k (h p) (SUC n)) (ring_0 k) (ring_0 k)
                      (ring_1 k))`
        SUBST1_TAC THENL
         [REWRITE_TAC[ring_pow] THEN LOCALGL2_MAT2_MUL_TAC THEN
          REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
          LOCALGL2_RING_TAC;
          ALL_TAC] THEN
        USE_THEN "inv" (MP_TAC o SPECL
         [`ring_mat2 (ring_pow k ((h:A->B) p) (SUC n)) (ring_0 k) (ring_0 k)
                     (ring_1 k):B^2^2`;
          `ring_mat2 (ring_1 k)
             (ring_mul k (ring_pow k ((h:A->B) p) n) (h(y:A)))
             (ring_0 k) (ring_1 k):B^2^2`]) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
        ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL]];
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN LOCALGL2_MAT2_MUL_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
      LOCALGL2_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (f:B^2^2->complex)
         (ring_mat2 (ring_pow k ((h:A->B) p) (SUC m)) (ring_0 k) (ring_0 k)
                    (h p)) =
        b * f(ring_mat2 (ring_pow k (h p) m) (ring_0 k) (ring_0 k)
                        (ring_1 k))`
  (LABEL_TAC "h2") THENL
   [X_GEN_TAC `m:num` THEN
    SUBGOAL_THEN `ring_pow k ((h:A->B) p) m IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_pow k ((h:A->B) p) (SUC m)) (ring_0 k) (ring_0 k)
                (h p) =
      ring_matrix_mul k
       (ring_mat2 (ring_pow k (h p) m) (ring_0 k) (ring_0 k) (ring_1 k))
       (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN LOCALGL2_MAT2_MUL_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
      LOCALGL2_RING_TAC;
      USE_THEN "cen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B^2^2->complex)
     (ring_mat2 (ring_pow k ((h:A->B) p) 0) (ring_0 k) (ring_0 k)
                (ring_1 k)) = Cx(&0) /\
    f(ring_mat2 (ring_pow k (h p) 0) (ring_0 k) (ring_0 k) (h p)) =
    f(ring_mat2 (ring_pow k (h p) (SUC 0)) (ring_0 k) (ring_0 k)
                (ring_1 k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_pow; GSYM RING_MATRIX_1_MAT2] THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN
    USE_THEN "cj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (f:B^2^2->complex)
         (ring_mat2 (ring_pow k ((h:A->B) p) n) (ring_0 k) (ring_0 k)
                    (ring_1 k)) = Cx(&0) /\
        f(ring_mat2 (ring_pow k (h p) (SUC n)) (ring_0 k) (ring_0 k)
                    (ring_1 k)) = Cx(&0)`
  (LABEL_TAC "van") THENL
   [ALL_TAC;
    X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(f:B^2^2->complex)
       (ring_mat2 (ring_pow k ((h:A->B) p) n) (ring_0 k) (ring_0 k)
                  (ring_1 k))` THEN
    CONJ_TAC THENL
     [USE_THEN "cj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_POW];
      ASM_REWRITE_TAC[]]] THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "h1" (MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[COMPLEX_RING `x * z + z = (x + Cx(&1)) * z`;
                COMPLEX_ENTIRE; GSYM CX_ADD; CX_INJ; REAL_OF_NUM_ADD;
                REAL_OF_NUM_EQ; ADD_EQ_0; ARITH_EQ];
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "h1" (MP_TAC o SPEC `SUC n`) THEN
    USE_THEN "h2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_ENTIRE;
                    CX_INJ; REAL_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The same for a DVR r with fraction field k and an irreducible p: such a   *)
(* function vanishes on all of GL_2(k). By the Cartan decomposition with     *)
(* integer exponents (GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) every         *)
(* element of GL_2(k) is                                                     *)
(* k1 * (diag(p,p)^m * diag(1,p^j)) * k2 with k1, k2 in K, m an integer and  *)
(* j a natural number; the powers of the centre are absorbed by              *)
(* GROUP_ZPOW_LEFT_EIGENFUNCTION_EQ_0.                                       *)
(* ------------------------------------------------------------------------- *)

let GL2_BIINVARIANT_HECKE_EIGENFUNCTION_EQ_0 = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool)
    (f:B^2^2->complex) a b.
        DVR r /\
        field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE c /\ ~(c = {}) /\ c SUBSET ring_carrier r /\
        (!x y. x IN group_carrier(general_linear_group k) /\
               y IN IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))
               ==> f(ring_matrix_mul k x y) = f x /\
                   f(ring_matrix_mul k y x) = f x) /\
        (!x. x IN group_carrier(general_linear_group k)
             ==> f(ring_matrix_mul k x
                    (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))) =
                 b * f x) /\
        (!x. x IN group_carrier(general_linear_group k)
             ==> vsum c (\y. f(ring_matrix_mul k x
                               (ring_mat2 (h p) (h y) (ring_0 k)
                                          (ring_1 k)))) +
                 f(ring_matrix_mul k x
                    (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))) =
                 a * f x) /\
        f(ring_matrix_1 k) = Cx(&0)
        ==> !x. x IN group_carrier(general_linear_group k) ==> f x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "van"
     (MATCH_MP GL2_HECKE_EIGENFUNCTION_DIAG_EQ_0 (CONJUNCT2 th)) THEN
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["dvr"; "fof"; "irr"; "fin"; "ne"; "cs"; "inv"; "cen"; "hk"; "f1"]
          (CONJUNCTS th))) THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" MP_TAC THEN SIMP_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!t:A. t IN ring_carrier r ==> (h:A->B) t IN ring_carrier k`
  (LABEL_TAC "hc") THENL
   [UNDISCH_TAC `ring_homomorphism(r,k) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN IMAGE (ring_matrix_map (h:A->B))
                   (group_carrier(general_linear_group r:(A^2^2)group))
        ==> y IN group_carrier(general_linear_group k)`
  (LABEL_TAC "kin") THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_GL_SUBGROUP)) THEN
    ASM_REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k) /\
    ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p) IN
    group_carrier(general_linear_group k) /\
    ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p) IN
    group_carrier(general_linear_group k) /\
    (!j. ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                   (ring_pow k ((h:A->B) p) j) IN
         group_carrier(general_linear_group k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_0; RING_UNIT_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group k)
      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) =
    ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p) /\
    group_mul (general_linear_group k)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
      (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) =
    ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RSO_GL_MUL] THEN CONJ_TAC THEN LOCALGL2_MAT2_MUL_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group k)
        ==> (f:B^2^2->complex)
             (group_mul (general_linear_group k)
               (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) x) =
            b * f x`
  (LABEL_TAC "ceng") THENL
   [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN REWRITE_TAC[RSO_GL_MUL] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k
        (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) (x:B^2^2) =
      ring_matrix_mul k x (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      USE_THEN "cen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
    GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[EXISTS_PAIR_THM; FST; SND; IN_DOUBLE_COSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:B^2^2` (X_CHOOSE_THEN `u2:B^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
  THEN
  SUBGOAL_THEN `?j. n - m:int = &j` (X_CHOOSE_TAC `j:num`) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_SUB_LE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `n:int = m + &j` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group k)
      (group_zpow (general_linear_group k)
        (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
      (group_zpow (general_linear_group k)
        (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (m + &j)) =
    group_mul (general_linear_group k)
      (group_zpow (general_linear_group k)
        (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k (h p) j))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `group_zpow (general_linear_group k)
        (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
        (m + &j) =
      group_mul (general_linear_group k)
        (group_zpow (general_linear_group k)
          (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) m)
        (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k (h p) j))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_POW; GL2_DIAG_GROUP_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group k:(B^2^2)group`;
      `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)`;
      `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)`;
      `m:int`] GROUP_MUL_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group k)
      (group_zpow (general_linear_group k)
        (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) m)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k (h p) j)) IN
    group_carrier(general_linear_group k) /\
    (f:B^2^2->complex)
     (group_mul (general_linear_group k)
       (group_zpow (general_linear_group k)
         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) m)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k (h p) j))) =
    Cx(&0)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group k:(B^2^2)group`; `f:B^2^2->complex`;
      `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)`; `b:complex`;
      `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                 (ring_pow k ((h:A->B) p) j)`]
     GROUP_ZPOW_LEFT_EIGENFUNCTION_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SPEC_TAC
   (`group_mul (general_linear_group k)
      (group_zpow (general_linear_group k)
        (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) m)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k (h p) j))`,
    `q:B^2^2`) THEN
  X_GEN_TAC `q:B^2^2` THEN STRIP_TAC THEN REWRITE_TAC[RSO_GL_MUL] THEN
  SUBGOAL_THEN `(u1:B^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [USE_THEN "kin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPECL
   [`ring_matrix_mul k (u1:B^2^2) (q:B^2^2)`; `u2:B^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "inv" (MP_TAC o SPECL [`q:B^2^2`; `u1:B^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* A pointwise linear relation between integrable complex functions          *)
(* passes to the integrals:                                                  *)
(* if sum_i u_i + v = a * w on the carrier then                              *)
(* sum_i int u_i + int v = a * int w.                                        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_VSUM_ADD_EQ_LMUL = prove
 (`!(m:A measure_space) (t:B->bool) (u:B->A->complex) v w a.
        FINITE t /\ (!i. i IN t ==> measure_integrable m (u i)) /\
        measure_integrable m v /\ measure_integrable m w /\
        (!x. x IN measure_carrier m
             ==> vsum t (\i. u i x) + v x = a * w x)
        ==> vsum t (\i. measure_integral m (u i)) + measure_integral m v =
            a * measure_integral m w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `u:B->A->complex`; `t:B->bool`]
    MEASURE_INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. vsum t (\i:B. (u:B->A->complex) i x)`;
    `v:A->complex`] MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `w:A->complex`; `a:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC RSO_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The component at a prime of an adelic matrix (local_at) as a group        *)
(* homomorphism, the embedding of the local group at P into GL2 of the       *)
(* adeles, and the components of an embedded element.                        *)
(* ------------------------------------------------------------------------- *)

let RSO_LOCAL_AT_MAP = prove
 (`!(k:A ring) P (gx:rso_ad^2^2).
        local_at k P gx =
        ring_matrix_map (\x. x P) (ring_matrix_map SND gx)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[local_at; ring_matrix_map; CART_EQ; LAMBDA_BETA]);;

let RSO_LOCAL_AT_HOM = prove
 (`!(k:A ring) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> group_homomorphism
             (general_linear_group(adele_ring k):(rso_ad^2^2)group,
              general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (local_at k P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `local_at (k:A ring) P =
    ring_matrix_map (\x:rso_fa. x P) o
    (ring_matrix_map SND:rso_ad^2^2->rso_fa^2^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; RSO_LOCAL_AT_MAP]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `general_linear_group(finite_adele_ring(ring_of_integers (k:A ring)))
    :(rso_fa^2^2)group` THEN
  CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
    MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

let RSO_EMBED_HOM = prove
 (`!(k:A ring) (P:A->bool).
        group_homomorphism
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P))
            :(rso_lf^2^2)group,
          general_linear_group(adele_ring k):(rso_ad^2^2)group)
         (\x. finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
      :(rso_lf^2^2)group`;
    `general_linear_group(finite_adele_ring(ring_of_integers (k:A ring)))
      :(rso_fa^2^2)group`;
    `general_linear_group(adele_ring (k:A ring)):(rso_ad^2^2)group`;
    `local_gl_embedding (ring_of_integers (k:A ring)) P
      :rso_lf^2^2->rso_fa^2^2`;
    `finite_gl_embedding (k:A ring):rso_fa^2^2->rso_ad^2^2`]
   GROUP_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING; o_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC GROUP_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING]);;

let RSO_LOCAL_AT_EMBED = prove
 (`!(k:A ring) P Q (m:rso_lf^2^2).
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> local_at k Q
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) =
            if Q = P then m
            else ring_matrix_1
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) Q))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RSO_LOCAL_AT_MAP; FINITE_GL_EMBEDDING_COMPONENTS] THEN
  MATCH_MP_TAC LOCAL_GL_EMBEDDING_COMPONENT THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let RSO_LOCAL_INTEGRAL_SUBGROUP = prove
 (`!(k:A ring) (P:A->bool).
        local_integral_set k P subgroup_of
        (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) P))
         :(rso_lf^2^2)group)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
  MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]);;

(* ------------------------------------------------------------------------- *)
(* Levels (cbd_level): a level is a subgroup of the finite adelic group;     *)
(* its elements are integral units at every prime; for a prime P outside     *)
(* the bad set it contains the embedded integral units at P.                 *)
(* ------------------------------------------------------------------------- *)

let RSO_LEVEL_FACTS = prove
 (`!(k:A ring) s (U:rso_ad^2^2->bool).
        cbd_level k s U
        ==> U subgroup_of general_linear_group(adele_ring k) /\
            U SUBSET finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP OPEN_IN_SUBSET) (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[]);;

let RSO_INTEGRAL_FINITE_ADELES_COMPONENT = prove
 (`!(r:A ring) P (x:rso_fa).
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN integral_finite_adeles r
        ==> x P IN IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ring_carrier(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[]);;

(* A matrix of GL2 of the finite adeles whose entries, and those of its      *)
(* inverse, are integral at P has its component at P in the image of GL2 of  *)
(* the completed integers.                                                   *)

let RSO_LOCAL_INTEGRAL_CRITERION = prove
 (`!(r:A ring) P (z:rso_fa^2^2).
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        z IN group_carrier(general_linear_group(finite_adele_ring r)) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> (z$i$j) P IN
                   IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ring_carrier(adic_completion_ring r P))) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((ring_matrix_inv (finite_adele_ring r) z)$i$j) P IN
                   IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ring_carrier(adic_completion_ring r P)))
        ==> ring_matrix_map (\x. x P) z IN
            IMAGE (ring_matrix_map
                    (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a}))
                  (group_carrier(general_linear_group
                                  (adic_completion_ring r P)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `z:rso_fa^2^2`]
    FINITE_ADELE_GL2_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
       {a | ring_regular (adic_completion_ring r P) a}`;
    `ring_matrix_map (\x:rso_fa. x (P:A->bool)) (z:rso_fa^2^2)`]
   RING_MATRIX_MAP_GL_IMAGE_ENTRIES) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIMINDEX_2] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2]);;

let RSO_FINITE_LEVEL_ZERO_LOCAL = prove
 (`!(r:A ring) P (z:rso_fa^2^2).
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        z IN finite_level_zero r (ring_carrier r)
        ==> ring_matrix_map (\x. x P) z IN
            IMAGE (ring_matrix_map
                    (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a}))
                  (group_carrier(general_linear_group
                                  (adic_completion_ring r P)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_level_zero; finite_level_zero_matrix; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC RSO_LOCAL_INTEGRAL_CRITERION THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RSO_INTEGRAL_FINITE_ADELES_COMPONENT THEN
  ASM_SIMP_TAC[ETA_AX]);;

let RSO_LEVEL_LOCAL_INTEGRAL = prove
 (`!(k:A ring) s (U:rso_ad^2^2->bool) P x.
        cbd_level k s U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ x IN U
        ==> local_at k P x IN local_integral_set k P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[is_integral_level] THEN
  DISCH_THEN(MP_TAC o SPEC `x:rso_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[RSO_LOCAL_AT_MAP; LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  MATCH_MP_TAC RSO_FINITE_LEVEL_ZERO_LOCAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; ring_matrix_map]);;

let RSO_LEVEL_EMBED = prove
 (`!(k:A ring) s (U:rso_ad^2^2->bool) P (m:rso_lf^2^2).
        number_field k /\ cbd_level k s U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\ m IN local_integral_set k P
        ==> finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P m) IN U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["sub"; "int"; "opn"; "fs"; "ps"; "c6"; "c7"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(m:rso_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_LOCAL_INTEGRAL_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `m:rso_lf^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "c6" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `ring_carrier(ring_of_integers (k:A ring))`;
      `m:rso_lf^2^2`] FINITE_GL_EMBEDDING_LOCAL_INTEGRAL_LEVEL_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_IDEAL_CARRIER] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
          PRIME_IMP_PROPER_IDEAL) THEN
        ASM_REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN DISCH_TAC THEN
        UNDISCH_TAC `~(P = ring_carrier(ring_of_integers (k:A ring)))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
        UNDISCH_TAC `(m:rso_lf^2^2) IN local_integral_set (k:A ring) P` THEN
        REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
        MP_TAC(ISPECL
         [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
          `fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
          `ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) P)
            {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) P) a}`;
          `m:rso_lf^2^2`] RING_MATRIX_MAP_GL_IMAGE_ENTRIES) THEN
        ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; DIMINDEX_2] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      REWRITE_TAC[IN_INTER; adelic_level_one; adelic_level_zero;
                  finite_level_one; finite_level_zero;
                  finite_level_one_matrix; IN_ELIM_THM] THEN
      SIMP_TAC[]];
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "ps" (MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `q:A->bool = P` THENL
     [UNDISCH_TAC `(q:A->bool) IN s` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RSO_LOCAL_AT_EMBED; RSO_GL_ID]]);;

(* The idele norm of the determinant is 1 on a level (after the local lemma  *)
(* H119Q of FLT/spectralleaves.ml).                                          *)

let RSO_FINITE_EMBEDDING_DET_NORM = prove
 (`!(k:A ring) (q:rso_fa^2^2).
        number_field k /\
        finite_gl_embedding k q IN
          adelic_level_zero k (ring_carrier(ring_of_integers k))
        ==> idele_norm k (ring_matrix_det (adele_ring k)
                           (finite_gl_embedding k q)) = &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IDELE_NORM_DET_ADELIC_LEVEL_ZERO] THEN
  MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `e:A->complex` THEN
  DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `(lambda i j. FST(finite_gl_embedding (k:A ring)
       (q:rso_fa^2^2)$i$j) e):complex^2^2 =
    ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; finite_gl_embedding; ring_matrix_1] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION; COMPLEX_RING_CLAUSES];
    REWRITE_TAC[RING_MATRIX_DET_1; COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX;
                REAL_ABS_NUM]]);;

let RSO_LEVEL_DET_NORM = prove
 (`!(k:A ring) s (U:rso_ad^2^2->bool) x.
        number_field k /\ cbd_level k s U /\ x IN U
        ==> idele_norm k (ring_matrix_det (adele_ring k) x) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSO_LEVEL_FACTS) THEN
  SUBGOAL_THEN `(x:rso_ad^2^2) IN finite_adelic_gl_subgroup (k:A ring)`
  MP_TAC THENL
   [UNDISCH_TAC
     `(U:rso_ad^2^2->bool) SUBSET finite_adelic_gl_subgroup (k:A ring)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:rso_fa^2^2`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC RSO_FINITE_EMBEDDING_DET_NORM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[adelic_level_zero; IN_ELIM_THM] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `cbd_level (k:A ring) s (U:rso_ad^2^2->bool)` THEN
    REWRITE_TAC[cbd_level; is_integral_level] THEN
    DISCH_THEN(MP_TAC o SPEC
      `finite_gl_embedding (k:A ring) (q:rso_fa^2^2):rso_ad^2^2` o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* A finite adelic matrix with component 1 at P commutes with the embedded   *)
(* local matrices at P.                                                      *)

let RSO_LOCAL_TRIVIAL_COMMUTES = prove
 (`!(k:A ring) P (y:rso_ad^2^2) (m:rso_lf^2^2).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        y IN finite_adelic_gl_subgroup k /\
        local_at k P y =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring k) y
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(y:rso_ad^2^2) IN finite_adelic_gl_subgroup (k:A ring)` THEN
  REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:rso_fa^2^2`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
    (ISPEC `k:A ring` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o CONJUNCT1) THEN
  REWRITE_TAC[RSO_GL_MUL] THEN DISCH_THEN(LABEL_TAC "fmul") THEN
  SUBGOAL_THEN
   `local_gl_embedding (ring_of_integers (k:A ring)) P (m:rso_lf^2^2) IN
    group_carrier(general_linear_group
                   (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`]
     (ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
       GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `m:rso_lf^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fmul" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FINITE_ADELE_MATRIX_LOCAL_COMM THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [RSO_LOCAL_AT_MAP; FINITE_GL_EMBEDDING_COMPONENTS]) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);;

(* ------------------------------------------------------------------------- *)
(* Coset systems of a level at a prime P outside its bad set. An element a   *)
(* of the level is emb_P(a0) * a1 with a0 an integral unit at P and a1 in    *)
(* the level with component 1 at P, so that a1 commutes with the embedded    *)
(* local matrices: the splitting that HECKE_COSET_SYSTEM_SPLIT_TRANSFER      *)
(* (FLT/automorphic.ml) asks for.                                            *)
(* ------------------------------------------------------------------------- *)

let RSO_LEVEL_SPLIT = prove
 (`!(k:A ring) s (U:rso_ad^2^2->bool) P (d:rso_lf^2^2) a.
        number_field k /\ cbd_level k s U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        d IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        a IN U
        ==> ?a0 a1.
              a0 IN local_integral_set k P /\ a1 IN U /\
              a = group_mul (general_linear_group(adele_ring k))
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) P a0)) a1 /\
              group_mul (general_linear_group(adele_ring k)) a1
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P d)) =
              group_mul (general_linear_group(adele_ring k))
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P d)) a1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSO_LEVEL_FACTS) THEN
  SUBGOAL_THEN
   `local_at (k:A ring) P (a:rso_ad^2^2) IN local_integral_set k P`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSO_LEVEL_LOCAL_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:rso_ad^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w0 = local_at (k:A ring) P (a:rso_ad^2^2)` THEN
  SUBGOAL_THEN
   `(w0:rso_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_LOCAL_INTEGRAL_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `w0:rso_lf^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (w0:rso_lf^2^2)) IN
    (U:rso_ad^2^2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSO_LEVEL_EMBED THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (w0:rso_lf^2^2)) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (a:rso_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_at (k:A ring) P
      (group_mul (general_linear_group(adele_ring k))
        (group_inv (general_linear_group(adele_ring k))
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P (w0:rso_lf^2^2))))
        (a:rso_ad^2^2)) =
    ring_matrix_1
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_LOCAL_AT_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV;
                   RSO_LOCAL_AT_EMBED; GROUP_MUL_LINV; RSO_GL_ID]);
    ALL_TAC] THEN
  ABBREV_TAC
   `e0:rso_ad^2^2 =
    finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) P (w0:rso_lf^2^2))` THEN
  MAP_EVERY EXISTS_TAC
   [`w0:rso_lf^2^2`;
    `group_mul (general_linear_group(adele_ring k))
      (group_inv (general_linear_group(adele_ring k)) e0)
      (a:rso_ad^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k))
      (group_inv (general_linear_group(adele_ring k)) e0) (a:rso_ad^2^2) IN
    (U:rso_ad^2^2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC
   `a1:rso_ad^2^2 =
    group_mul (general_linear_group(adele_ring k))
      (group_inv (general_linear_group(adele_ring k)) e0)
      (a:rso_ad^2^2)` THEN
  REWRITE_TAC[RSO_GL_MUL] THEN
  MATCH_MP_TAC RSO_LOCAL_TRIVIAL_COMMUTES THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(U:rso_ad^2^2->bool) SUBSET finite_adelic_gl_subgroup (k:A ring)` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* A coset system of the local double coset K d K at P, embedded at P, is a  *)
(* coset system of the level at emb_P(d).                                    *)

let RSO_COSET_SYSTEM_LEVEL = prove
 (`!(k:A ring) s (U:rso_ad^2^2->bool) P (d:rso_lf^2^2) t.
        number_field k /\ cbd_level k s U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        d IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        hecke_coset_system
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (local_integral_set k P) d t (\y. y)
        ==> hecke_coset_system (general_linear_group(adele_ring k)) U
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P d))
             (IMAGE (\x. finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) P x)) t)
             (\y. y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
      :(rso_lf^2^2)group`;
    `general_linear_group(adele_ring (k:A ring)):(rso_ad^2^2)group`;
    `\x:rso_lf^2^2. finite_gl_embedding (k:A ring)
                     (local_gl_embedding (ring_of_integers k) P x)`;
    `local_integral_set (k:A ring) P`;
    `U:rso_ad^2^2->bool`;
    `d:rso_lf^2^2`;
    `t:rso_lf^2^2->bool`] HECKE_COSET_SYSTEM_SPLIT_TRANSFER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSO_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[RSO_EMBED_HOM; RSO_LOCAL_INTEGRAL_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `m:rso_lf^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC RSO_LEVEL_EMBED THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `m:rso_lf^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:rso_ad^2^2->bool`; `P:A->bool`;
      `finite_gl_embedding (k:A ring)
        (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))`]
     RSO_LEVEL_LOCAL_INTEGRAL) THEN
    ASM_SIMP_TAC[RSO_LOCAL_AT_EMBED];
    X_GEN_TAC `a:rso_ad^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC RSO_LEVEL_SPLIT THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* The explicit representatives diag(1,p) and [p b; 0 1] (b in c) over the   *)
(* fraction field of a domain r with an irreducible p: diag(1,p) is none of  *)
(* the others, and b is determined by [p b; 0 1].                            *)

let RSO_LOCAL_REPS_FACTS = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool).
        field_of_fractions(r,k) h /\ ring_irreducible r p /\
        c SUBSET ring_carrier r
        ==> ~(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
              IMAGE (\b. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c) /\
            (!b b'. b IN c /\ b' IN c /\
                    ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k) =
                    ring_mat2 (h p) (h b') (ring_0 k) (ring_1 k)
                    ==> b = b')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(ring_unit r p)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier r /\ y IN ring_carrier r /\ (h:A->B) x = h y
            ==> x = y`
  (LABEL_TAC "inj") THENL
   [UNDISCH_TAC `ring_monomorphism(r,k) (h:A->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (MP_TAC o AP_TERM `\m:B^2^2. m$1$1` o CONJUNCT1)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_unit r (p:A))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `p:A = ring_1 r`
     (fun th -> REWRITE_TAC[th; RING_UNIT_1]) THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_1; ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_1];
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[]]);;

(* The explicit coset system of a level at a prime P outside its bad set:    *)
(* the embedding at P of diag(1,pu) and the [pu e; 0 1], e in a residue      *)
(* system c modulo an irreducible pu of the completion at P; it has          *)
(* N(P) + 1 members.                                                         *)

let RSO_COSET_SYSTEM_EXPLICIT = prove
 (`!(k:A ring) s (U:rso_ad^2^2->bool) P pu c t.
        number_field k /\ cbd_level k s U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu /\
        c SUBSET ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
        (!y. y IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
             ==> ?!e. e IN c /\
                      ring_divides
                       (adic_completion_ring (ring_of_integers k) P) pu
                       (ring_sub
                         (adic_completion_ring (ring_of_integers k) P)
                         y e)) /\
        ring_mat2
         (ring_1(fraction_ring
           (adic_completion_ring (ring_of_integers k) P)))
         (ring_0(fraction_ring
           (adic_completion_ring (ring_of_integers k) P)))
         (ring_0(fraction_ring
           (adic_completion_ring (ring_of_integers k) P)))
         (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
           {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) P) a} pu)
        INSERT
        IMAGE
         (\e. ring_mat2
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) P) a} pu)
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) P) a} e)
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))
               (ring_1(fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))) c = t
        ==> hecke_coset_system (general_linear_group(adele_ring k)) U
             (hecke_generator k P)
             (IMAGE (\x. finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) P x)) t)
             (\y. y) /\
            t HAS_SIZE (ideal_norm (ring_of_integers k) P + 1) /\
            t SUBSET
            group_carrier(general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "lev"; "pr"; "pn"; "ps"; "irr"; "cs"; "rep"; "tdef"]
         (CONJUNCTS th))) THEN
  USE_THEN "nf" (ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "hg"))))) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `u0:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `h = ring_fractionate (adic_completion_ring (ring_of_integers k) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers k)
                                                 (P:A->bool)) a}` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] LOCAL_INTEGRAL_SET_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lis" o SYM) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `h:(num->A->bool)->rso_lf`; `pu:num->A->bool`;
    `c:(num->A->bool)->bool`] GL2_LOCAL_HECKE_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "loc") THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `h:(num->A->bool)->rso_lf`; `pu:num->A->bool`;
    `t:rso_lf^2^2->bool`; `\y:rso_lf^2^2. y`]
   GL2_HECKE_COSET_SYSTEM_DIAG_PI_HAS_SIZE_NORM_ADD_ONE) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; GSYM ideal_norm] THEN
  DISCH_THEN(LABEL_TAC "siz") THEN
  SUBGOAL_THEN
   `ring_mat2 ((h:(num->A->bool)->rso_lf) pu)
      (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
      (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
      (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
    IN group_carrier(general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
    ring_mat2
      ((h:(num->A->bool)->rso_lf)
        (adic_completion_ring_map (ring_of_integers k) P (u0:A)))
      (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
      (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
      (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
    IN group_carrier(general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_OF_FRACTIONS_DIAG_IRREDUCIBLE_IN_GL THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:rso_lf^2^2.
        x IN t
        ==> x IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
  (LABEL_TAC "tc") THENL
   [MP_TAC(ISPECL
     [`general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       :(rso_lf^2^2)group`;
      `local_integral_set (k:A ring) P`;
      `ring_mat2 ((h:(num->A->bool)->rso_lf) pu)
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`;
      `t:rso_lf^2^2->bool`; `\y:rso_lf^2^2. y`]
     HECKE_COSET_SYSTEM_REPS_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[RSO_LOCAL_INTEGRAL_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `h:(num->A->bool)->rso_lf`;
    `adic_completion_ring_map (ring_of_integers k) P (u0:A)`;
    `pu:num->A->bool`] LOCAL_HECKE_DOUBLE_COSET_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "dce") THEN
  USE_THEN "dce" (fun th -> USE_THEN "loc" (MP_TAC o
    REWRITE_RULE[MATCH_MP HECKE_COSET_SYSTEM_DOUBLE_COSET_EQ th])) THEN
  DISCH_THEN(LABEL_TAC "loc2") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:rso_ad^2^2->bool`; `P:A->bool`;
    `ring_mat2
      ((h:(num->A->bool)->rso_lf)
        (adic_completion_ring_map (ring_of_integers k) P (u0:A)))
      (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
      (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
      (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`;
    `t:rso_lf^2^2->bool`] RSO_COSET_SYSTEM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* What membership in a class space gives (by unfolding cbd_class_space,     *)
(* production_pins_of, isotypic_cusp_form_at, adelic_cusp_form and           *)
(* automorphic_function).                                                    *)
(* ------------------------------------------------------------------------- *)

let RSO_MEMBER_FACTS = prove
 (`!(k:A ring) s0 xc (U:rso_ad^2^2->bool) s chis N a b chi ac f.
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac)
        ==> is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc f /\
            f IN measure_lp
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) (&2) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) f /\
            (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                    y IN U
                    ==> f(ring_matrix_mul (adele_ring k) gx y) = f gx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at; adelic_cusp_form; automorphic_function;
              is_ls_xi_function] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let RSO_MEMBER_HECKE = prove
 (`!(k:A ring) s0 xc (U:rso_ad^2^2->bool) s chis N a b chi ac f P.
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s)
        ==> (?reps.
               hecke_coset_system (general_linear_group(adele_ring k)) U
                (hecke_generator k P)
                (0..ideal_norm (ring_of_integers k) P) reps /\
               !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                    ==> vsum (0..ideal_norm (ring_of_integers k) P)
                          (\i. f(ring_matrix_mul (adele_ring k) gx
                                   (reps i))) =
                        a P * f gx) /\
            (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
                  ==> f(ring_matrix_mul (adele_ring k)
                         (ring_matrix_scalar (adele_ring k)
                           (ring_matrix_det (adele_ring k)
                             (hecke_generator k P))) gx) =
                      inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
                      b P * f gx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at; hecke_coset_system] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["x1"; "x2"; "x3"; "x4"; "x5"; "x6"; "x7"; "x8"; "hk"; "ce"]
         (CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "hk" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJ_ASSOC];
    REMOVE_THEN "ce" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[]]);;

let RSO_EMBED_INJ = prove
 (`!(k:A ring) P (x:rso_lf^2^2) y.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        y IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P x) =
        finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P y)
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`ring_of_integers(k:A ring)`; `P:A->bool`]
   GROUP_MONOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPEC `k:A ring`
   GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* RS_MEMBER_HECKE_EXPLICIT: the Hecke equation of a member of a class space *)
(* at a prime P outside its bad set, with the explicit representatives. The  *)
(* class space gives the equation for some coset system indexed by 0..N(P);  *)
(* the explicit system gives the same sum (HECKE_COSET_SYSTEM_SUM_EQ; the    *)
(* member is right invariant under the level).                               *)
(* ------------------------------------------------------------------------- *)

let RS_MEMBER_HECKE_EXPLICIT = prove
 (`!(k:A ring) s0 xc U s chis N a b chi ac f P pu c
   (gx:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ cbd_level k s U /\
     f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s) /\
     ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu /\
     c SUBSET ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
     (!y. y IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
          ==> ?!e. e IN c /\
                   ring_divides (adic_completion_ring (ring_of_integers k) P)
                     pu
                     (ring_sub (adic_completion_ring (ring_of_integers k) P)
                               y e)) /\
     gx IN group_carrier(general_linear_group(adele_ring k))
     ==> c HAS_SIZE ideal_norm (ring_of_integers k) P /\
         vsum c
          (\e. f(ring_matrix_mul (adele_ring k) gx
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) P
                      (ring_mat2
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) P)
                          {t | ring_regular
                                (adic_completion_ring (ring_of_integers k) P)
                                t}
                          pu)
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) P)
                          {t | ring_regular
                                (adic_completion_ring (ring_of_integers k) P)
                                t}
                          e)
                        (ring_0(fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)))
                        (ring_1(fraction_ring
                          (adic_completion_ring (ring_of_integers k) P))))))))
         +
         f(ring_matrix_mul (adele_ring k) gx
            (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) P
                (ring_mat2
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)))
                  (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) P)
                    {t | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) t}
                    pu))))) =
         a P * f gx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "lev"; "mem"; "pr"; "pn"; "ps"; "irr"; "cs"; "rep"; "gx"]
         (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:rso_ad^2^2->bool`; `P:A->bool`;
    `pu:num->A->bool`; `c:(num->A->bool)->bool`]
   RSO_COSET_SYSTEM_EXPLICIT) THEN
  ASM_REWRITE_TAC[FORALL_UNWIND_THM1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "es")
    (CONJUNCTS_THEN2 (LABEL_TAC "sz") (LABEL_TAC "tc"))) THEN
  USE_THEN "nf" (ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  FIRST_ASSUM(fun fof -> USE_THEN "irr" (fun irr -> USE_THEN "cs" (fun cs ->
    MP_TAC(MATCH_MP RSO_LOCAL_REPS_FACTS (CONJ fof (CONJ irr cs)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ni") (LABEL_TAC "ri")) THEN
  SUBGOAL_THEN
   `(c:(num->A->bool)->bool) HAS_SIZE
    ideal_norm (ring_of_integers (k:A ring)) P`
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(CONJUNCT1(REWRITE_RULE[HAS_SIZE] th)))
  THENL
   [REMOVE_THEN "ri" (fun ri ->
      REWRITE_TAC[GSYM(MATCH_MP HAS_SIZE_IMAGE_INJ_EQ ri)]) THEN
    USE_THEN "sz" MP_TAC THEN REWRITE_TAC[HAS_SIZE; FINITE_INSERT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "mem" (LABEL_TAC "inv" o last o CONJUNCTS o
    MATCH_MP RSO_MEMBER_FACTS) THEN
  USE_THEN "mem" (fun m -> USE_THEN "pr" (fun p -> USE_THEN "pn" (fun n ->
    USE_THEN "ps" (fun q ->
      MP_TAC(CONJUNCT1(MATCH_MP RSO_MEMBER_HECKE
               (CONJ m (CONJ p (CONJ n q))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `reps:num->rso_ad^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "sys") (LABEL_TAC "eq"))) THEN
  USE_THEN "lev" (STRIP_ASSUME_TAC o MATCH_MP RSO_LEVEL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gen" o CONJUNCT1) THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `gx:rso_ad^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun sub -> USE_THEN "gen" (fun gen -> USE_THEN "sys" (fun sys ->
    USE_THEN "es" (fun es -> USE_THEN "inv" (fun inv ->
      USE_THEN "gx" (fun gxt ->
        MP_TAC(REWRITE_RULE[RSO_GL_MUL]
         (MATCH_MP HECKE_COSET_SYSTEM_SUM_EQ
           (end_itlist CONJ
             [sub; gen; sys; es; REWRITE_RULE[GSYM RSO_GL_MUL] inv;
              gxt]))))))))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN
   `!x y:rso_lf^2^2.
        x IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        y IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        finite_gl_embedding (k:A ring)
          (local_gl_embedding (ring_of_integers k) P x) =
        finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P y)
        ==> x = y`
  (LABEL_TAC "einj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RSO_EMBED_INJ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `P:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "sz" MP_TAC THEN SIMP_TAC[HAS_SIZE]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:rso_lf^2^2`; `y:rso_lf^2^2`] THEN STRIP_TAC THEN
    USE_THEN "einj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tc" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN
                         ASM_REWRITE_TAC[]);
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT2 VSUM_CLAUSES) o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o lhand o snd) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_ACCEPT_TAC VECTOR_ADD_SYM);;

(* ------------------------------------------------------------------------- *)
(* The weighted pairing on a slab fundamental domain (spectrum_pairing k s0  *)
(* (&1) u v = the integral over s0 of u * cnj v * |det|^-1): it depends on   *)
(* u, v on GL2 of the adeles only; its integrand is integrable for square    *)
(* integrable u, v; the adjoint of right translation in the form used here.  *)
(* ------------------------------------------------------------------------- *)

let RSO_SLAB_CARRIER = prove
 (`!(k:A ring) alpha beta (s0:rso_ad^2^2->bool).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> measure_carrier
             (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s0) = s0 /\
            s0 SUBSET group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `&1:real` o
    MATCH_MP SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  SIMP_TAC[]);;

let RSO_PAIRING_EQ_ON = prove
 (`!(k:A ring) alpha beta s0 (u:rso_ad^2^2->complex) u' v v'.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> u gx = u' gx) /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> v gx = v' gx)
        ==> spectrum_pairing k s0 (&1) u v =
            spectrum_pairing k s0 (&1) u' v'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[spectrum_pairing] THEN
  MATCH_MP_TAC RSO_INTEGRAL_EQ_ON THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:rso_ad^2^2->bool`] RSO_SLAB_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(gx:rso_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let RSO_PAIRING_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 (u:rso_ad^2^2->complex) v.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        u IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
        v IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2)
        ==> measure_integrable
             (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s0)
             (\gx. u gx * cnj(v gx) *
                   Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                      rpow (-- &1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:rso_ad^2^2->bool`; `&1:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `hm = restrict_measure
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                 (general_linear_topology (adele_ring k)
                                          (adele_topology k)) m)
          (s0:rso_ad^2^2->bool)` THEN
  SUBGOAL_THEN
   `(\gx:rso_ad^2^2.
        u gx * cnj(v gx) *
        Cx(idele_norm k (ring_matrix_det (adele_ring k) gx) rpow (-- &1))) =
    (\gx. (cnj(v gx) * u gx) * Cx(spectrum_weight (k:A ring) (&1) gx))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; spectrum_weight] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_COMPLEX_MUL_BOUNDED THEN
  EXISTS_TAC `alpha rpow -- &1 + beta rpow -- &1` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`hm:(rso_ad^2^2)measure_space`; `v:rso_ad^2^2->complex`;
      `u:rso_ad^2^2->complex`] MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    SUBGOAL_THEN
     `(\gx:rso_ad^2^2. Cx(spectrum_weight (k:A ring) (&1) gx)) =
      (\w:real^1. Cx(drop w)) o (lift o spectrum_weight k (&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_CX_DROP];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `gx:rso_ad^2^2`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC]);;

let RSO_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc (u:rso_ad^2^2->complex) v y.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc (&1) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc u /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc v /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) u /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        u IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
        v IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> (\gx. u(ring_matrix_mul (adele_ring k) gx y)) IN
            measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
            spectrum_pairing k s0 (&1)
              (\gx. u(ring_matrix_mul (adele_ring k) gx y)) v =
            Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow &1) *
            spectrum_pairing k s0 (&1) u
              (\gx. v(ring_matrix_mul (adele_ring k) gx
                       (group_inv (general_linear_group(adele_ring k)) y)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_slab_fundamental_domain; hecke_character] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
    `xc:rso_ad->complex`; `&1:real`; `u:rso_ad^2^2->complex`;
    `v:rso_ad^2^2->complex`; `y:rso_ad^2^2`]
   RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ASM_REWRITE_TAC[spectrum_pairing] THEN SIMP_TAC[]);;

(* A right translate of a continuous square integrable function that is      *)
(* left invariant under GL2(k) with central character xc is of the same      *)
(* kind (the square integrability is a conclusion of the tree's adjoint      *)
(* theorem).                                                                 *)

let RSO_TRANSLATE_NICE = prove
 (`!(k:A ring) alpha beta s0 xc (u:rso_ad^2^2->complex) c.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc (&1) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc u /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) u /\
        u IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
        c IN group_carrier(general_linear_group(adele_ring k))
        ==> is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc
              (\gx. u(ring_matrix_mul (adele_ring k) gx c)) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean)
              (\gx. u(ring_matrix_mul (adele_ring k) gx c)) /\
            (\gx. u(ring_matrix_mul (adele_ring k) gx c)) IN
            measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2)`,
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC
     `is_ls_xi_function (k:A ring) {x | ring_unit (adele_ring k) x} xc
        (u:rso_ad^2^2->complex)` THEN
    REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:A^2^2`; `gx:rso_ad^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)) gx)
          (c:rso_ad^2^2) =
        ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q)
          (ring_matrix_mul (adele_ring k) gx c)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
        MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL]];
      MAP_EVERY X_GEN_TAC [`z:rso_ad`; `gx:rso_ad^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (ring_matrix_scalar (adele_ring (k:A ring)) (z:rso_ad))
            (gx:rso_ad^2^2))
          (c:rso_ad^2^2) =
        ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
          (ring_matrix_mul (adele_ring k) gx c)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
                     RING_MATRIX_SCALAR; RING_UNIT_IN_CARRIER];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL]]];
    SUBGOAL_THEN
     `(\gx:rso_ad^2^2.
         (u:rso_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx c)) =
      u o (\gx. group_mul (general_linear_group(adele_ring (k:A ring)))
                  gx c)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; RSO_GL_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(rso_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_ID;
                 CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
      `xc:rso_ad->complex`; `u:rso_ad^2^2->complex`;
      `u:rso_ad^2^2->complex`; `c:rso_ad^2^2`] RSO_ADJOINT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* A pointwise linear relation between square integrable functions passes to *)
(* the pairings with a fixed square integrable x2.                           *)

let RSO_PAIRING_LINEAR = prove
 (`!(k:A ring) alpha beta s0 (x2:rso_ad^2^2->complex) (t:B->bool)
    (us:B->rso_ad^2^2->complex) v w a.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        x2 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        FINITE t /\
        (!i. i IN t
             ==> us i IN
                 measure_lp
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) (&2)) /\
        v IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
        w IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> vsum t (\i. us i gx) + v gx = a * w gx)
        ==> vsum t (\i. spectrum_pairing k s0 (&1) (us i) x2) +
            spectrum_pairing k s0 (&1) v x2 =
            a * spectrum_pairing k s0 (&1) w x2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[spectrum_pairing] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_VSUM_ADD_EQ_LMUL THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
      `(us:B->rso_ad^2^2->complex) i`; `x2:rso_ad^2^2->complex`]
     RSO_PAIRING_INTEGRABLE) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
      `v:rso_ad^2^2->complex`; `x2:rso_ad^2^2->complex`]
     RSO_PAIRING_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
      `w:rso_ad^2^2->complex`; `x2:rso_ad^2^2->complex`]
     RSO_PAIRING_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                   `s0:rso_ad^2^2->bool`] RSO_SLAB_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `gx:rso_ad^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `gx:rso_ad^2^2`) THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The pairing of a translate of x1 with x2, as a function of the            *)
(* translating element c: invariant under right multiplication by elements   *)
(* under which x1 is right invariant, and under left multiplication by       *)
(* elements of determinant norm 1 under which x2 is right invariant (the     *)
(* adjoint of right translation).                                            *)
(* ------------------------------------------------------------------------- *)

let RSO_PAIRING_RIGHT = prove
 (`!(k:A ring) alpha beta s0 (x1:rso_ad^2^2->complex) x2
    (U:rso_ad^2^2->bool) c w.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        U subgroup_of general_linear_group(adele_ring k) /\
        (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN U
                ==> x1(ring_matrix_mul (adele_ring k) gx y) = x1 gx) /\
        c IN group_carrier(general_linear_group(adele_ring k)) /\ w IN U
        ==> spectrum_pairing k s0 (&1)
              (\gx. x1(ring_matrix_mul (adele_ring k) gx
                         (ring_matrix_mul (adele_ring k) c w))) x2 =
            spectrum_pairing k s0 (&1)
              (\gx. x1(ring_matrix_mul (adele_ring k) gx c)) x2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RSO_PAIRING_EQ_ON THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(w:rso_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) (gx:rso_ad^2^2)
      (ring_matrix_mul (adele_ring k) (c:rso_ad^2^2) (w:rso_ad^2^2)) =
    ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) gx c) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL]]);;

let RSO_PAIRING_LEFT = prove
 (`!(k:A ring) alpha beta s0 xc (x1:rso_ad^2^2->complex) x2
    (U:rso_ad^2^2->bool) c w.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc (&1) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc x1 /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) x1 /\
        x1 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc x2 /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) x2 /\
        x2 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        U subgroup_of general_linear_group(adele_ring k) /\
        (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN U
                ==> x2(ring_matrix_mul (adele_ring k) gx y) = x2 gx) /\
        c IN group_carrier(general_linear_group(adele_ring k)) /\ w IN U /\
        idele_norm k (ring_matrix_det (adele_ring k) w) = &1
        ==> spectrum_pairing k s0 (&1)
              (\gx. x1(ring_matrix_mul (adele_ring k) gx
                         (ring_matrix_mul (adele_ring k) w c))) x2 =
            spectrum_pairing k s0 (&1)
              (\gx. x1(ring_matrix_mul (adele_ring k) gx c)) x2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(w:rso_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    group_inv (general_linear_group(adele_ring (k:A ring))) w IN
    (U:rso_ad^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
    `xc:rso_ad->complex`; `x1:rso_ad^2^2->complex`; `c:rso_ad^2^2`]
   RSO_TRANSLATE_NICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
    `xc:rso_ad->complex`;
    `\gx:rso_ad^2^2.
        (x1:rso_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx c)`;
    `x2:rso_ad^2^2->complex`; `w:rso_ad^2^2`] RSO_ADJOINT) THEN
  ASM_REWRITE_TAC[RPOW_ONE; COMPLEX_MUL_LID] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = a' /\ b' = b ==> a' = b' ==> a = b`) THEN
  CONJ_TAC THEN MATCH_MP_TAC RSO_PAIRING_EQ_ON THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A relation sum_i x1(gx * r_i) + x1(gx * d) = a * x1 gx (all gx) passes to *)
(* the pairings of the translates of x1 with x2; the case of a central       *)
(* scalar matrix.                                                            *)

let RSO_PAIRING_HECKE = prove
 (`!(k:A ring) alpha beta s0 xc (x1:rso_ad^2^2->complex) x2 (t:B->bool)
    (rs:B->rso_ad^2^2) d a c.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc (&1) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc x1 /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) x1 /\
        x1 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        x2 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        FINITE t /\
        (!i. i IN t
             ==> rs i IN group_carrier(general_linear_group(adele_ring k))) /\
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> vsum t (\i. x1(ring_matrix_mul (adele_ring k) gx (rs i))) +
                  x1(ring_matrix_mul (adele_ring k) gx d) = a * x1 gx) /\
        c IN group_carrier(general_linear_group(adele_ring k))
        ==> vsum t
             (\i. spectrum_pairing k s0 (&1)
                   (\gx. x1(ring_matrix_mul (adele_ring k) gx
                              (ring_matrix_mul (adele_ring k) c (rs i))))
                   x2) +
            spectrum_pairing k s0 (&1)
              (\gx. x1(ring_matrix_mul (adele_ring k) gx
                         (ring_matrix_mul (adele_ring k) c d))) x2 =
            a * spectrum_pairing k s0 (&1)
                  (\gx. x1(ring_matrix_mul (adele_ring k) gx c)) x2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "slab"; "hc"; "hm"; "ls"; "ct"; "l1"; "l2"; "ft"; "rs";
          "dg"; "pw"; "cg"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!c':rso_ad^2^2.
        c' IN group_carrier(general_linear_group(adele_ring k))
        ==> (\gx. (x1:rso_ad^2^2->complex)
                   (ring_matrix_mul (adele_ring k) gx c')) IN
            measure_lp
             (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s0) (&2)`
  (LABEL_TAC "tl") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
      `xc:rso_ad->complex`; `x1:rso_ad^2^2->complex`; `c':rso_ad^2^2`]
     RSO_TRANSLATE_NICE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RSO_PAIRING_LINEAR THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN USE_THEN "tl" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL];
    USE_THEN "tl" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL];
    USE_THEN "tl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "pw" (MP_TAC o SPEC
     `ring_matrix_mul (adele_ring (k:A ring)) (gx:rso_ad^2^2)
        (c:rso_ad^2^2)`) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN BINOP_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]]]);;

let RSO_PAIRING_CENTRE = prove
 (`!(k:A ring) alpha beta s0 xc (x1:rso_ad^2^2->complex) x2 z b c.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc (&1) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc x1 /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) x1 /\
        x1 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        x2 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        ring_unit (adele_ring k) z /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> x1(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) z) gx) =
                  b * x1 gx) /\
        c IN group_carrier(general_linear_group(adele_ring k))
        ==> spectrum_pairing k s0 (&1)
              (\gx. x1(ring_matrix_mul (adele_ring k) gx
                         (ring_matrix_mul (adele_ring k) c
                           (ring_matrix_scalar (adele_ring k) z)))) x2 =
            b * spectrum_pairing k s0 (&1)
                  (\gx. x1(ring_matrix_mul (adele_ring k) gx c)) x2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
    `xc:rso_ad->complex`; `x1:rso_ad^2^2->complex`;
    `x2:rso_ad^2^2->complex`; `{}:num->bool`; `\i:num. (c:rso_ad^2^2)`;
    `ring_matrix_scalar (adele_ring (k:A ring)) (z:rso_ad):rso_ad^2^2`;
    `b:complex`; `c:rso_ad^2^2`]
   (INST_TYPE [`:num`,`:B`] RSO_PAIRING_HECKE)) THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY;
                  VECTOR_ADD_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k) (gx:rso_ad^2^2)
        (ring_matrix_scalar (adele_ring (k:A ring)) (z:rso_ad)) =
      ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
        gx`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
                   RING_UNIT_IN_CARRIER];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* More on the embedding at P: products, the identity, and the scalar        *)
(* matrix of the determinant (computed by components: the determinant and    *)
(* scalar matrices commute with ring homomorphisms).                         *)
(* ------------------------------------------------------------------------- *)

let RSO_EMBED_MUL = prove
 (`!(k:A ring) P (x:rso_lf^2^2) y.
        x IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        y IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P
               (ring_matrix_mul
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 x y)) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P y))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_EMBED_HOM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[RSO_GL_MUL] THEN DISCH_THEN MATCH_ACCEPT_TAC);;

let RSO_EMBED_ID = prove
 (`!(k:A ring) (P:A->bool).
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P
           (ring_matrix_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
            :rso_lf^2^2)) =
        ring_matrix_1 (adele_ring k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_EMBED_HOM) THEN
  REWRITE_TAC[group_homomorphism; RSO_GL_ID] THEN SIMP_TAC[]);;

let RSO_EMBED_SCALAR_DET = prove
 (`!(k:A ring) P (m:rso_lf^2^2).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P
               (ring_matrix_scalar
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 (ring_matrix_det
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)) m)
                :rso_lf^2^2)) =
            ring_matrix_scalar (adele_ring k)
             (ring_matrix_det (adele_ring k)
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers (k:A ring)))
      (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELICGL2_LGE_RING_MATRIX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))
       :rso_ad^2^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_IMP_RING_MATRIX THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`]
   RING_HOMOMORPHISM_FST) THEN
  REWRITE_TAC[GSYM adele_ring] THEN DISCH_THEN(LABEL_TAC "hf") THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`]
   RING_HOMOMORPHISM_SND) THEN
  REWRITE_TAC[GSYM adele_ring] THEN DISCH_THEN(LABEL_TAC "hs") THEN
  SUBGOAL_THEN
   `FST(ring_matrix_det (adele_ring (k:A ring))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))
          :rso_ad^2^2)) =
    ring_1(infinite_adele_ring k) /\
    SND(ring_matrix_det (adele_ring (k:A ring))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))
          :rso_ad^2^2)) =
    ring_matrix_det (finite_adele_ring(ring_of_integers k))
      (local_gl_embedding (ring_of_integers k) P m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
        `FST:rso_ad->((A->complex)->complex)`;
        `finite_gl_embedding (k:A ring)
          (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))
         :rso_ad^2^2`] RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS; RING_MATRIX_DET_1] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`;
        `finite_adele_ring(ring_of_integers (k:A ring))`;
        `SND:rso_ad->rso_fa`;
        `finite_gl_embedding (k:A ring)
          (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))
         :rso_ad^2^2`] RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ; FINITE_GL_EMBEDDING_COMPONENTS] THEN
  USE_THEN "hf" (fun th ->
    REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
  USE_THEN "hs" (fun th ->
    REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
  ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `local_gl_embedding (ring_of_integers (k:A ring)) P
      (ring_matrix_scalar
        (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        (ring_matrix_det
          (fraction_ring(adic_completion_ring (ring_of_integers k) P))
          (m:rso_lf^2^2))
       :rso_lf^2^2)`;
    `ring_matrix_scalar (finite_adele_ring(ring_of_integers (k:A ring)))
      (ring_matrix_det (finite_adele_ring(ring_of_integers k))
        (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2)))
     :rso_fa^2^2`] FINITE_ADELE_MATRIX_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ADELICGL2_LGE_RING_MATRIX THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR THEN REWRITE_TAC[RING_MATRIX_DET];
      MATCH_MP_TAC RING_MATRIX_SCALAR THEN REWRITE_TAC[RING_MATRIX_DET]];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) q)`;
    `\x:rso_fa. x (q:A->bool)`;
    `local_gl_embedding (ring_of_integers (k:A ring)) P (m:rso_lf^2^2)`]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET_1; RING_MATRIX_SCALAR_1]);;

(* ------------------------------------------------------------------------- *)
(* The local step. P a prime outside s1 UNION s2, c a finite adelic element  *)
(* with component 1 at P. If the translate of x1 by c is orthogonal to x2,   *)
(* so is the translate by c * emb_P(m) for every m in GL2 of the completion  *)
(* at P: the function m |-> <translate of x1 by c * emb_P(m), x2> is         *)
(* invariant on both sides under the integral units at P, has the central    *)
(* character and satisfies the Hecke equation, so                            *)
(* GL2_BIINVARIANT_HECKE_EIGENFUNCTION_EQ_0 applies.                         *)
(* ------------------------------------------------------------------------- *)

let RSO_LOCAL_VANISH = prove
 (`!(k:A ring) alpha beta s0 xc U1 s1 U2 s2 chis N1 a1 b1 chi1 ac1
    (x1:rso_ad^2^2->complex) x2 P c.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc (&1) /\
        cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
        x1 IN cbd_class_space k s0 xc U1 s1 chis ((N1,a1,b1),chi1,ac1) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc x2 /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) x2 /\
        x2 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN U2
                ==> x2(ring_matrix_mul (adele_ring k) gx y) = x2 gx) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s1) /\ ~(P IN s2) /\
        c IN finite_adelic_gl_subgroup k /\
        local_at k P c =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        spectrum_pairing k s0 (&1)
          (\gx. x1(ring_matrix_mul (adele_ring k) gx c)) x2 = Cx(&0)
        ==> !m. m IN group_carrier(general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)))
                ==> spectrum_pairing k s0 (&1)
                      (\gx. x1(ring_matrix_mul (adele_ring k) gx
                                 (ring_matrix_mul (adele_ring k) c
                                   (finite_gl_embedding k
                                     (local_gl_embedding
                                       (ring_of_integers k) P m)))))
                      x2 = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "slab"; "hc"; "hm"; "lv1"; "lv2"; "mem"; "ls2"; "ct2";
          "l22"; "inv2"; "pr"; "pn"; "ps1"; "ps2"; "cf"; "lc"; "c0"]
         (CONJUNCTS th))) THEN
  USE_THEN "mem" (fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["ls1"; "l21"; "ct1"; "inv1"]
         (CONJUNCTS(MATCH_MP RSO_MEMBER_FACTS th)))) THEN
  USE_THEN "mem" (fun m -> USE_THEN "pr" (fun p -> USE_THEN "pn" (fun n ->
    USE_THEN "ps1" (fun q ->
      LABEL_TAC "cen1" (CONJUNCT2(MATCH_MP RSO_MEMBER_HECKE
               (CONJ m (CONJ p (CONJ n q))))))))) THEN
  SUBGOAL_THEN
   `(c:rso_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "cg") THENL
   [USE_THEN "cf" MP_TAC THEN
    SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "lv1" (STRIP_ASSUME_TAC o MATCH_MP RSO_LEVEL_FACTS) THEN
  USE_THEN "lv2" (STRIP_ASSUME_TAC o MATCH_MP RSO_LEVEL_FACTS) THEN
  USE_THEN "nf" (ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "hg"))))) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `u0:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w0c") (LABEL_TAC "irr")) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    RING_IDEAL_COSET_REPS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `P:A->bool`; `u0:A`; `c0:A->bool`]
   DEDEKIND_ADIC_COMPLETION_RESIDUE_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "csub") (LABEL_TAC "crep")) THEN
  USE_THEN "nf" (fun nf -> USE_THEN "lv1" (fun lv -> USE_THEN "mem" (fun me ->
   USE_THEN "pr" (fun pr -> USE_THEN "pn" (fun pn -> USE_THEN "ps1" (fun ps ->
    USE_THEN "irr" (fun irr -> USE_THEN "csub" (fun cs ->
     USE_THEN "crep" (fun cr ->
      let gxa = ASSUME
       `(gx:rso_ad^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` in
      LABEL_TAC "he"
       (GEN `gx:rso_ad^2^2` (DISCH (concl gxa)
         (MATCH_MP RS_MEMBER_HECKE_EXPLICIT
           (end_itlist CONJ
             [nf; lv; me; pr; pn; ps; irr; cs; cr; gxa]))))))))))))) THEN
  USE_THEN "cg" (fun cg -> USE_THEN "he" (fun th ->
    LABEL_TAC "csz" (CONJUNCT1(MP (SPEC `c:rso_ad^2^2` th) cg)))) THEN
  USE_THEN "csz" (fun cz ->
    REMOVE_THEN "he" (LABEL_TAC "hke" o REWRITE_RULE[cz])) THEN
  ABBREV_TAC
   `h = ring_fractionate (adic_completion_ring (ring_of_integers k) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers k)
                                                 (P:A->bool)) a}` THEN
  ABBREV_TAC
   `w0 = adic_completion_ring_map (ring_of_integers (k:A ring)) P (u0:A)` THEN
  ABBREV_TAC
   `cs = IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) P)
               (c0:A->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] LOCAL_INTEGRAL_SET_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lis" o SYM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!e:num->A->bool.
        e IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
        ==> (h:(num->A->bool)->rso_lf) e IN
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  (LABEL_TAC "hcar") THENL
   [UNDISCH_TAC
     `ring_homomorphism
       (adic_completion_ring (ring_of_integers (k:A ring)) P,
        fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (h:(num->A->bool)->rso_lf)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(w0 = ring_0(adic_completion_ring (ring_of_integers (k:A ring)) P))`
  ASSUME_TAC THENL
   [USE_THEN "irr" MP_TAC THEN SIMP_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(num->A->bool)->rso_lf) w0 IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
    ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (h w0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `h:(num->A->bool)->rso_lf`; `w0:num->A->bool`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e. e IN cs
         ==> ring_mat2 ((h:(num->A->bool)->rso_lf) w0) (h e)
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) P)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) P))) IN
             group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)))) /\
    ring_mat2
     (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     ((h:(num->A->bool)->rso_lf) w0) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
    ring_mat2 ((h:(num->A->bool)->rso_lf) w0)
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (h w0) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
    ring_mat2 ((h:(num->A->bool)->rso_lf) w0)
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P))) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "rg") STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
    ASM_REWRITE_TAC[RING_UNIT_1; RING_0] THEN REPEAT STRIP_TAC THEN
    USE_THEN "hcar" MATCH_MP_TAC THEN
    USE_THEN "csub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P
        (ring_mat2 ((h:(num->A->bool)->rso_lf) w0)
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))
          (h w0))) =
    ring_matrix_scalar (adele_ring k)
      (ring_matrix_det (adele_ring k) (hecke_generator k P))`
  (LABEL_TAC "zemb") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`;
      `ring_mat2 ((h:(num->A->bool)->rso_lf) w0)
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`]
     RSO_EMBED_SCALAR_DET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO] THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x r:rso_lf^2^2.
        x IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        r IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring (k:A ring)) (c:rso_ad^2^2)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P
                 (ring_matrix_mul
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)) x r))) =
            ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k) c
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P x)))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P r))`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RSO_EMBED_MUL] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX; ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:rso_lf^2^2.
        x IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring (k:A ring)) (c:rso_ad^2^2)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x)) IN
            group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "cxg") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL; ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `h:(num->A->bool)->rso_lf`; `w0:num->A->bool`;
    `cs:(num->A->bool)->bool`;
    `\m:rso_lf^2^2.
        spectrum_pairing (k:A ring) s0 (&1)
          (\gx. (x1:rso_ad^2^2->complex)
                 (ring_matrix_mul (adele_ring k) gx
                   (ring_matrix_mul (adele_ring k) c
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) P m)))))
          x2`;
    `(a1:(A->bool)->complex) P`;
    `inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P))) *
     (b1:(A->bool)->complex) P`]
   GL2_BIINVARIANT_HECKE_EIGENFUNCTION_EQ_0) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "csz" MP_TAC THEN SIMP_TAC[HAS_SIZE];
    USE_THEN "crep" (MP_TAC o SPEC
     `ring_0(adic_completion_ring (ring_of_integers (k:A ring)) P)`) THEN
    REWRITE_TAC[RING_0; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` (MP_TAC o CONJUNCT1) o
      CONJUNCT1) THEN
    SET_TAC[];
    MAP_EVERY X_GEN_TAC [`x:rso_lf^2^2`; `y:rso_lf^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:rso_lf^2^2) IN
      group_carrier(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_LOCAL_INTEGRAL_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `y:rso_lf^2^2` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC RSO_PAIRING_RIGHT THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `U1:rso_ad^2^2->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "cxg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RSO_LEVEL_EMBED THEN
        EXISTS_TAC `s1:(A->bool)->bool` THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring (k:A ring)) (c:rso_ad^2^2)
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P
             (ring_matrix_mul
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P))
               (y:rso_lf^2^2) x))) =
        ring_matrix_mul (adele_ring k)
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P y))
         (ring_matrix_mul (adele_ring k) c
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P x)))`
      SUBST1_TAC THENL
       [USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]) THEN
        MP_TAC(ISPECL
         [`k:A ring`; `P:A->bool`; `c:rso_ad^2^2`; `y:rso_lf^2^2`]
         RSO_LOCAL_TRIVIAL_COMMUTES) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
                     ADELICGL2_FGE_LGE_GL];
        ALL_TAC] THEN
      MATCH_MP_TAC RSO_PAIRING_LEFT THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `xc:rso_ad->complex`;
        `U2:rso_ad^2^2->bool`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "cxg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RSO_LEVEL_EMBED THEN
        EXISTS_TAC `s2:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RSO_LEVEL_DET_NORM THEN
        MAP_EVERY EXISTS_TAC
         [`s2:(A->bool)->bool`; `U2:rso_ad^2^2->bool`] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSO_LEVEL_EMBED THEN
        EXISTS_TAC `s2:(A->bool)->bool` THEN ASM_REWRITE_TAC[]]];
    X_GEN_TAC `x:rso_lf^2^2` THEN DISCH_TAC THEN
    USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "zemb" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RSO_PAIRING_CENTRE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `xc:rso_ad->complex`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN USE_THEN "cen1" ACCEPT_TAC;
      USE_THEN "cxg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:rso_lf^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
      `xc:rso_ad->complex`; `x1:rso_ad^2^2->complex`;
      `x2:rso_ad^2^2->complex`; `cs:(num->A->bool)->bool`;
      `\e:num->A->bool.
          finite_gl_embedding (k:A ring)
           (local_gl_embedding (ring_of_integers k) P
             (ring_mat2 ((h:(num->A->bool)->rso_lf) w0) (h e)
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))
               (ring_1(fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))))`;
      `finite_gl_embedding (k:A ring)
        (local_gl_embedding (ring_of_integers k) P
          (ring_mat2
            (ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) P)))
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) P)))
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) P)))
            ((h:(num->A->bool)->rso_lf) w0)))`;
      `(a1:(A->bool)->complex) P`;
      `ring_matrix_mul (adele_ring (k:A ring)) (c:rso_ad^2^2)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P (x:rso_lf^2^2)))`]
     RSO_PAIRING_HECKE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "csz" MP_TAC THEN SIMP_TAC[HAS_SIZE];
        X_GEN_TAC `e:num->A->bool` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
        ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
        USE_THEN "cxg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN BINOP_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num->A->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th])];
    REWRITE_TAC[RSO_EMBED_ID] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (c:rso_ad^2^2)
        (ring_matrix_1 (adele_ring k)) = c`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      USE_THEN "c0" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* An element of GL2 of the adeles is an integral unit at almost all primes  *)
(* (the finite adeles are a restricted product; the same for the inverse).   *)
(* ------------------------------------------------------------------------- *)

let RSO_MATRIX_INTEGRAL_ALMOST_ALL = prove
 (`!(r:A ring) (m:rso_fa^2^2).
        ring_matrix (finite_adele_ring r) m
        ==> FINITE
             {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                  ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                          ==> (m$i$j) P IN
                              IMAGE (ring_fractionate
                                      (adic_completion_ring r P)
                                      {a | ring_regular
                                            (adic_completion_ring r P) a})
                                    (ring_carrier
                                      (adic_completion_ring r P)))}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2; FINITE_ADELE_RING;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  REWRITE_TAC[DE_MORGAN_THM; SET_RULE
   `{x | p x /\ q x /\ (r1 x \/ r2 x \/ r3 x \/ r4 x)} =
    {x | p x /\ q x /\ r1 x} UNION {x | p x /\ q x /\ r2 x} UNION
    {x | p x /\ q x /\ r3 x} UNION {x:B | p x /\ q x /\ r4 x}`;
    FINITE_UNION] THEN
  ASM_REWRITE_TAC[]);;

let RSO_NONINTEGRAL_FINITE = prove
 (`!(k:A ring) (c:rso_ad^2^2).
        c IN group_carrier(general_linear_group(adele_ring k))
        ==> FINITE
             {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(local_at k P c IN local_integral_set k P)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELICGL2_SND_GL) THEN
  ABBREV_TAC `cf:rso_fa^2^2 = ring_matrix_map SND (c:rso_ad^2^2)` THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `cf:rso_fa^2^2`]
    RSO_MATRIX_INTEGRAL_ALMOST_ALL) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `ring_matrix_inv (finite_adele_ring(ring_of_integers (k:A ring)))
       (cf:rso_fa^2^2)`] RSO_MATRIX_INTEGRAL_ALMOST_ALL) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  UNDISCH_TAC
   `~(local_at (k:A ring) q (c:rso_ad^2^2) IN local_integral_set k q)` THEN
  REWRITE_TAC[RSO_LOCAL_AT_MAP; LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSO_LOCAL_INTEGRAL_CRITERION THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Splitting off the component at a prime P: a finite adelic element c is    *)
(* c' * emb_P(m) with m its component at P and c' finite adelic with         *)
(* component 1 at P and the components of c at the other primes.             *)
(* ------------------------------------------------------------------------- *)

let RSO_PEEL = prove
 (`!(k:A ring) P (c:rso_ad^2^2).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        c IN finite_adelic_gl_subgroup k
        ==> ?c' m.
              c' IN finite_adelic_gl_subgroup k /\
              m IN group_carrier(general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))) /\
              local_at k P c' =
              ring_matrix_1
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
              (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
                   ~(Q = P)
                   ==> local_at k Q c' = local_at k Q c) /\
              ring_matrix_mul (adele_ring k) c'
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)) = c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:rso_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c:rso_ad^2^2) IN finite_adelic_gl_subgroup (k:A ring)` THEN
    SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_LOCAL_AT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lh") THEN
  SUBGOAL_THEN
   `local_at (k:A ring) P (c:rso_ad^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
  ASSUME_TAC THENL
   [USE_THEN "lh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `m = local_at (k:A ring) P (c:rso_ad^2^2)` THEN
  SUBGOAL_THEN
   `?mi:rso_lf^2^2.
        mi IN group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers (k:A ring)) P))) /\
        ring_matrix_mul
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) m mi =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        ring_matrix_mul
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) mi m =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  (X_CHOOSE_THEN `mi:rso_lf^2^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `group_inv (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))
        (m:rso_lf^2^2)` THEN
    REWRITE_TAC[GSYM RSO_GL_MUL; GSYM RSO_GL_ID] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (mi:rso_lf^2^2)) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (mi:rso_lf^2^2)) IN
    finite_adelic_gl_subgroup k /\
    finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_mul (adele_ring (k:A ring)) (c:rso_ad^2^2)
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P (mi:rso_lf^2^2)))`;
    `m:rso_lf^2^2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `k:A ring` FINITE_ADELIC_GL_SUBGROUP)) THEN
    REWRITE_TAC[subgroup_of; RSO_GL_MUL] THEN ASM_SIMP_TAC[];
    USE_THEN "lh" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[RSO_GL_MUL] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RSO_LOCAL_AT_EMBED]);
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] RSO_LOCAL_AT_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `local_at (k:A ring) Q (c:rso_ad^2^2) IN
      group_carrier(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) Q)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[RSO_GL_MUL] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[th; RSO_LOCAL_AT_EMBED; RING_MATRIX_MUL_RID;
                   GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `mi:rso_lf^2^2`; `m:rso_lf^2^2`]
     RSO_EMBED_MUL) THEN
    ASM_REWRITE_TAC[RSO_EMBED_ID] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_mul (adele_ring k) (c:rso_ad^2^2)
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P (mi:rso_lf^2^2))))
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P (m:rso_lf^2^2))) =
      ring_matrix_mul (adele_ring k) c
       (ring_matrix_mul (adele_ring k)
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P mi))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P m)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]]]);;

(* ------------------------------------------------------------------------- *)
(* Induction over the primes outside s1 UNION s2 at which a finite adelic    *)
(* element c is not an integral unit (finitely many): the translate of x1    *)
(* by c is orthogonal to x2 for ALL finite adelic c.                         *)
(* ------------------------------------------------------------------------- *)

let RSO_TRANSLATES_VANISH = prove
 (`!(k:A ring) alpha beta s0 xc U1 s1 U2 s2 chis N1 a1 b1 chi1 ac1
    (x1:rso_ad^2^2->complex) x2.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc (&1) /\
        cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
        x1 IN cbd_class_space k s0 xc U1 s1 chis ((N1,a1,b1),chi1,ac1) /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc x2 /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) x2 /\
        x2 IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0) (&2) /\
        (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN U2
                ==> x2(ring_matrix_mul (adele_ring k) gx y) = x2 gx) /\
        (!c. c IN finite_adelic_gl_subgroup k /\
             (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN s1 UNION s2)
                  ==> local_at k P c IN local_integral_set k P)
             ==> spectrum_pairing k s0 (&1)
                   (\gx. x1(ring_matrix_mul (adele_ring k) gx c)) x2 =
                 Cx(&0))
        ==> !c. c IN finite_adelic_gl_subgroup k
                ==> spectrum_pairing k s0 (&1)
                      (\gx. x1(ring_matrix_mul (adele_ring k) gx c)) x2 =
                    Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "slab"; "hc"; "hm"; "lv1"; "lv2"; "mem"; "ls2"; "ct2";
          "l22"; "inv2"; "base"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!c:rso_ad^2^2.
        c IN finite_adelic_gl_subgroup k
        ==> FINITE
             {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                  ~(P = {ring_0 k}) /\ ~(P IN s1 UNION s2) /\
                  ~(local_at k P c IN local_integral_set k P)}`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `c:rso_ad^2^2` THEN
    SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RSO_NONINTEGRAL_FINITE o CONJUNCT1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (c:rso_ad^2^2).
        c IN finite_adelic_gl_subgroup k /\
        CARD {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                  ~(P = {ring_0 k}) /\ ~(P IN s1 UNION s2) /\
                  ~(local_at k P c IN local_integral_set k P)} = n
        ==> spectrum_pairing k s0 (&1)
              (\gx. (x1:rso_ad^2^2->complex)
                     (ring_matrix_mul (adele_ring k) gx c)) x2 = Cx(&0)`
  (fun th -> X_GEN_TAC `c:rso_ad^2^2` THEN DISCH_TAC THEN
             MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]) THEN
  INDUCT_TAC THEN X_GEN_TAC `c:rso_ad^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "card")) THEN
  USE_THEN "fin" (MP_TAC o SPEC `c:rso_ad^2^2`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fc")]) THENL
   [USE_THEN "base" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "fc" (MP_TAC o MATCH_MP CARD_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?P. P IN
        {P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\ ~(P IN s1 UNION s2) /\
             ~(local_at k P (c:rso_ad^2^2) IN local_integral_set k P)}`
  MP_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
    REMOVE_THEN "card" MP_TAC THEN ASM_REWRITE_TAC[CARD_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (LABEL_TAC "pin")) THEN
  USE_THEN "pin" MP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:rso_ad^2^2`] RSO_PEEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':rso_ad^2^2` (X_CHOOSE_THEN `m:rso_lf^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "cf'") (CONJUNCTS_THEN2 (LABEL_TAC "mg")
      (CONJUNCTS_THEN2 (LABEL_TAC "lc'") (CONJUNCTS_THEN2 (LABEL_TAC "oth")
        (LABEL_TAC "ceq"))))))) THEN
  SUBGOAL_THEN
   `ring_matrix_1
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
    IN local_integral_set k P`
  (LABEL_TAC "one") THENL
   [REWRITE_TAC[GSYM RSO_GL_ID] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    REWRITE_TAC[RSO_LOCAL_INTEGRAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
         ~(Q = {ring_0 k}) /\ ~(Q IN s1 UNION s2) /\
         ~(local_at k Q (c':rso_ad^2^2) IN local_integral_set k Q)} =
    {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
         ~(Q = {ring_0 k}) /\ ~(Q IN s1 UNION s2) /\
         ~(local_at k Q (c:rso_ad^2^2) IN local_integral_set k Q)}
    DELETE P`
  (LABEL_TAC "del") THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN
    ASM_CASES_TAC `Q:A->bool = P` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN ASM_REWRITE_TAC[IN_UNION];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) Q` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `Q = {ring_0 (k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "oth" (MP_TAC o SPEC `Q:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c':rso_ad^2^2` o check (is_forall o concl))
  THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[CARD_DELETE] THEN ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "ceq" (SUBST1_TAC o SYM) THEN
  MP_TAC(INST [`c':rso_ad^2^2`,`c:rso_ad^2^2`]
    (SPEC_ALL RSO_LOCAL_VANISH)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement RS_ORTH_TRANSLATES.                                         *)
(* ------------------------------------------------------------------------- *)

let RS_ORTH_TRANSLATES = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 chis
    N1 a1 b1 chi1 ac1 N2 a2 b2 chi2 ac2 x1 x2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
     hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
     (!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u) /\
     cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
     x1 IN cbd_class_space k s0 xc1 U1 s1 chis ((N1,a1,b1),chi1,ac1) /\
     x2 IN cbd_class_space k s0 xc2 U2 s2 chis ((N2,a2,b2),chi2,ac2) /\
     (!(g1:rso_ad^2^2) (g2:rso_ad^2^2).
          g1 IN finite_adelic_gl_subgroup k /\
          g2 IN finite_adelic_gl_subgroup k /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s1 UNION s2)
               ==> local_at k P g1 IN local_integral_set k P /\
                   local_at k P g2 IN local_integral_set k P)
          ==> measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m)
                 s0)
               (\gx. x1(ring_matrix_mul (adele_ring k) gx g1) *
                     cnj(x2(ring_matrix_mul (adele_ring k) gx g2)) *
                     Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                        rpow (-- &1))) = Cx(&0))
     ==> !(g1:rso_ad^2^2) (g2:rso_ad^2^2).
            g1 IN finite_adelic_gl_subgroup k /\
            g2 IN finite_adelic_gl_subgroup k
            ==> measure_integrable
                 (restrict_measure
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) m)
                   s0)
                 (\gx. x1(ring_matrix_mul (adele_ring k) gx g1) *
                       cnj(x2(ring_matrix_mul (adele_ring k) gx g2)) *
                       Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                          rpow (-- &1))) /\
                measure_integral
                 (restrict_measure
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) m)
                   s0)
                 (\gx. x1(ring_matrix_mul (adele_ring k) gx g1) *
                       cnj(x2(ring_matrix_mul (adele_ring k) gx g2)) *
                       Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                          rpow (-- &1))) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "slab"; "hc1"; "hm1"; "hc2"; "hm2"; "xeq"; "lv1"; "lv2";
          "mem1"; "mem2"; "orth"] (CONJUNCTS th))) THEN
  USE_THEN "mem1" (fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["ls1"; "l21"; "ct1"; "inv1"]
         (CONJUNCTS(MATCH_MP RSO_MEMBER_FACTS th)))) THEN
  USE_THEN "mem2" (fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["ls2'"; "l22"; "ct2"; "inv2"]
         (CONJUNCTS(MATCH_MP RSO_MEMBER_FACTS th)))) THEN
  SUBGOAL_THEN
   `is_ls_xi_function (k:A ring) {x | ring_unit (adele_ring k) x} xc1
      (x2:rso_ad^2^2->complex)`
  (LABEL_TAC "ls2") THENL
   [USE_THEN "ls2'" MP_TAC THEN
    REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN
    USE_THEN "xeq" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:rso_ad^2^2.
        c IN finite_adelic_gl_subgroup (k:A ring)
        ==> c IN group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "fga") THENL
   [SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_1 (adele_ring (k:A ring)):rso_ad^2^2) IN
    finite_adelic_gl_subgroup k`
  (LABEL_TAC "one") THENL
   [REWRITE_TAC[GSYM RSO_GL_ID] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    REWRITE_TAC[FINITE_ADELIC_GL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:rso_ad^2^2.
        c IN finite_adelic_gl_subgroup (k:A ring) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s1 UNION s2)
             ==> local_at k P c IN local_integral_set k P)
        ==> spectrum_pairing k s0 (&1)
              (\gx. (x1:rso_ad^2^2->complex)
                     (ring_matrix_mul (adele_ring k) gx c)) x2 = Cx(&0)`
  (LABEL_TAC "base") THENL
   [X_GEN_TAC `c:rso_ad^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "cint")) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `spectrum_pairing (k:A ring) s0 (&1)
        (\gx. (x1:rso_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) gx c))
        (\gx. (x2:rso_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) gx
                 (ring_matrix_1 (adele_ring k))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RSO_PAIRING_EQ_ON THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      REWRITE_TAC[spectrum_pairing] THEN
      USE_THEN "orth" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "cint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_LOCAL_AT_HOM) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[group_homomorphism; RSO_GL_ID] THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
        REWRITE_TAC[GSYM RSO_GL_ID] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
        REWRITE_TAC[RSO_LOCAL_INTEGRAL_SUBGROUP]]];
    ALL_TAC] THEN
  MP_TAC(INST [`xc1:rso_ad->complex`,`xc:rso_ad->complex`]
    (SPEC_ALL RSO_TRANSLATES_VANISH)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "van") THEN
  MAP_EVERY X_GEN_TAC [`g1:rso_ad^2^2`; `g2:rso_ad^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1f") (LABEL_TAC "g2f")) THEN
  USE_THEN "fga" (fun fg -> USE_THEN "g1f" (fun th ->
    LABEL_TAC "g1g" (MATCH_MP fg th))) THEN
  USE_THEN "fga" (fun fg -> USE_THEN "g2f" (fun th ->
    LABEL_TAC "g2g" (MATCH_MP fg th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
    `xc1:rso_ad->complex`; `x1:rso_ad^2^2->complex`; `g1:rso_ad^2^2`]
   RSO_TRANSLATE_NICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t1ls")
    (CONJUNCTS_THEN2 (LABEL_TAC "t1ct") (LABEL_TAC "t1l2"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
    `xc1:rso_ad->complex`; `x2:rso_ad^2^2->complex`; `g2:rso_ad^2^2`]
   RSO_TRANSLATE_NICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t2ls")
    (CONJUNCTS_THEN2 (LABEL_TAC "t2ct") (LABEL_TAC "t2l2"))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
      `\gx:rso_ad^2^2.
          (x1:rso_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx g1)`;
      `\gx:rso_ad^2^2.
          (x2:rso_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx g2)`]
     RSO_PAIRING_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?yi:rso_ad^2^2.
        yi IN finite_adelic_gl_subgroup (k:A ring) /\
        yi IN group_carrier(general_linear_group(adele_ring k)) /\
        group_inv (general_linear_group(adele_ring k)) yi = g2`
  (X_CHOOSE_THEN `yi:rso_ad^2^2` (CONJUNCTS_THEN2 (LABEL_TAC "yf")
    (CONJUNCTS_THEN2 (LABEL_TAC "yg") (LABEL_TAC "yinv")))) THENL
   [EXISTS_TAC
     `group_inv (general_linear_group(adele_ring (k:A ring)))
                (g2:rso_ad^2^2)` THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[FINITE_ADELIC_GL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (yi:rso_ad^2^2)
                    (g1:rso_ad^2^2) IN
    finite_adelic_gl_subgroup k`
  (LABEL_TAC "yg1") THENL
   [REWRITE_TAC[GSYM RSO_GL_MUL] THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[FINITE_ADELIC_GL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `spectrum_pairing (k:A ring) s0 (&1)
      (\gx. (x1:rso_ad^2^2->complex)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) gx (yi:rso_ad^2^2))
               (g1:rso_ad^2^2))) x2 = Cx(&0)`
  (LABEL_TAC "lhs0") THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `spectrum_pairing (k:A ring) s0 (&1)
        (\gx. (x1:rso_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) gx
                 (ring_matrix_mul (adele_ring k) (yi:rso_ad^2^2)
                                  (g1:rso_ad^2^2)))) x2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RSO_PAIRING_EQ_ON THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rso_ad^2^2` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(idele_norm (k:A ring)
        (ring_matrix_det (adele_ring k) (yi:rso_ad^2^2)) rpow &1 = &0)`
  (LABEL_TAC "nz") THENL
   [REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "yg" MP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rso_ad^2^2->bool`;
    `xc1:rso_ad->complex`;
    `\gx:rso_ad^2^2.
        (x1:rso_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx g1)`;
    `x2:rso_ad^2^2->complex`; `yi:rso_ad^2^2`] RSO_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
  REWRITE_TAC[spectrum_pairing]);;

(* ------------------------------------------------------------------------- *)
(* Restore the parsing state.                                                *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "rso_ad";;
remove_type_abbrev "rso_fa";;
remove_type_abbrev "rso_lf";;
the_interface := cbd_rs_orthtranslates_saved_interface;;
type_invention_error := cbd_rs_orthtranslates_saved_tie;;
