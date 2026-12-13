(* ========================================================================= *)
(* The residual data of an elliptic curve as the R = T theorems take them.   *)
(*                                                                           *)
(* Setting: qb an algebraically closed field of characteristic 0, Galois     *)
(* over its prime subfield (qbar_setting qb); an integral model (A1,..,A6)   *)
(* with nonzero discriminant that is semistable and has irreducible          *)
(* p-torsion, p an odd prime; k a finite field of characteristic p with an   *)
(* embedding emb of the field with p elements such that every monic          *)
(* quadratic polynomial over that field splits in k; Smin the set of p and   *)
(* of the primes q other than p at which the p-torsion is ramified, Sp the   *)
(* set of the ideals (q), q in Smin; a place (Vq q,M q) of qb over every     *)
(* prime q; G', top' and res the Galois group, the Krull topology and the    *)
(* restriction of the maximal extension of the prime subfield unramified     *)
(* outside Sp.                                                               *)
(*                                                                           *)
(* The main theorems:                                                        *)
(*   ML_RB_DATA   there is a map r from ALL maps of qb to the 2 x 2 matrices *)
(*                over k that is, on the Galois group, the base change by    *)
(*                emb of the representation on the p-torsion (for a basis    *)
(*                P, Q) and has the residual antecedents of the R = T        *)
(*                theorems of FLT/twtowerh1.ml, in their text (those on      *)
(*                r in TAYLOR_WILES_R_EQ_T_QBAR_UNCOND_COMPATIBLE): a        *)
(*                homomorphism on the Galois group; odd; r t = r (res t) for *)
(*                every map t; of finite level; absolutely irreducible; the  *)
(*                eigenvalues in k; absolutely irreducible on the subgroups  *)
(*                of index 2; for p = 3 the order of the image not divisible *)
(*                by 9; ramified and unipotent on inertia at the primes of   *)
(*                Smin other than p; a discrete G'-module; its               *)
(*                G'-endomorphisms scalars; the first continuous cohomology  *)
(*                of the adjoint module free of some finite rank d.          *)
(*   ML_RB_DELTA  for a ring l with a residue map pl onto k, complete for    *)
(*                the kernel of pl, and r as in ML_RB_DATA: a map delta'     *)
(*                with values in l on G' such that the determinant of r is   *)
(*                pl o delta' on G', delta' t = delta' (res t) for every map *)
(*                t, and delta' (res t) is congruent to c modulo (p^e) for   *)
(*                every t in the Galois group that raises the p^e-th roots   *)
(*                of unity to the power c (the p-adic cyclotomic character). *)
(* Beside them: ML_RB_EC_REP (the theorems of Elliptic/ on ec_galois_rep in  *)
(* one statement, at the prime subfield and the integral model) and          *)
(* ML_RB_FACTOR (for any residual representation r0 over a field that is     *)
(* unramified outside Sp and any embedding emb of its field: the base change *)
(* made to factor through res, with all the properties above that do not     *)
(* speak of the curve).                                                      *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  1. Over the field with p elements everything is in Elliptic/ and         *)
(*     FLT/galrepindex2.ml (ML_RB_EC_REP): residual, odd, irreducible,       *)
(*     hence absolutely irreducible; absolutely irreducible on the subgroups *)
(*     of index 2 for a semistable model; unipotent on inertia away from p;  *)
(*     unramified at q exactly when the torsion is; cyclotomic determinant.  *)
(*  2. The base change by emb keeps these properties (the base change        *)
(*     theorems of FLT/galrep.ml, galrepcond.ml, galrepindex2.ml;            *)
(*     GALOIS_REP_ODD_BASE_CHANGE here). It is unramified outside Sp by the  *)
(*     choice of Smin, so GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS_THROUGH of   *)
(*     FLT/twtower.ml gives a map r that agrees with it on the Galois        *)
(*     group and satisfies r t = r (res t) for all t. The properties only    *)
(*     see the values on the Galois group (the lemmas _AGREE here).          *)
(*  3. On G' the map r is a homomorphism with open kernel, so a discrete     *)
(*     module; absolute irreducibility descends to G', which gives the       *)
(*     scalar endomorphisms; the first cohomology of the adjoint module is   *)
(*     finite, and a finite module over a field is free (the three lemmas    *)
(*     GALOIS_REP_UNRAMIFIED_OUTSIDE_.. here, from FLT/twprimesq.ml and      *)
(*     twtower.ml).                                                          *)
(*  4. The eigenvalues: trace and determinant of r t are the images of those *)
(*     over the field with p elements, and the quadratics split in k. For    *)
(*     p = 3: MATRIX_ACTION_BASE_CHANGE_F3_IMAGE_NOT_9.                      *)
(*  5. delta' is ladic_cyclotomic_character qb p followed by a ring          *)
(*     homomorphism from the p-adic integers to l                            *)
(*     (LADIC_CYCLOTOMIC_CHARACTER_COMPLETE_RING here); it does not change   *)
(*     under res because the p-power roots of unity lie in the extension     *)
(*     unramified outside Sp; modulo the kernel of pl it is the cyclotomic   *)
(*     character modulo p, which is the determinant of the p-torsion.        *)
(*                                                                           *)
(* The first section has general lemmas.                                     *)
(* No new definitions. The variables Sp, Vq and t stand where the R = T      *)
(* theorems write S, V and g.                                                *)
(*                                                                           *)
(* Loading. No file of the tree loads both the chain of Elliptic/ and the    *)
(* R = T tower, so the needs lines are ordered and pinned so that every file *)
(* is read under the numeral priorities of a fresh load of the line that     *)
(* brings it:                                                                *)
(*   Elliptic/ecindextwo.ml    first, as in a fresh load. For                *)
(*                             EC_GALOIS_REP_RESTRICT_INDEX_2; it brings     *)
(*                             Elliptic/ecgalcond.ml (EC_GALOIS_REP_         *)
(*                             UNIPOTENT_ON_INERTIA, _DET_CYCLOTOMIC),       *)
(*                             ecoddtame.ml (EC_GALOIS_REP_ODD), ecgalq.ml,  *)
(*                             ecgalrep.ml, ecgalfrob.ml (GXB_QBAR_CURVE)    *)
(*                             and FLT/galrepindex2.ml.                      *)
(*   FLT/twtower.ml       for GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS_         *)
(*                             THROUGH and QBAR_UNRAMIFIED_OUTSIDE_          *)
(*                             ABSOLUTELY_IRREDUCIBLE; it brings FLT/        *)
(*                             twprimesq.ml (FINITE_GALOIS_UNRAMIFIED_       *)
(*                             OUTSIDE_COHOMOLOGY_1), twprimes.ml (MATRIX_   *)
(*                             ACTION_BASE_CHANGE_F3_IMAGE_NOT_9),           *)
(*                             kummerfinite.ml, galrepdeform.ml and          *)
(*                             ladicchar.ml (the cyclotomic character).      *)
(*     The files that this line adds to the first one are read in six        *)
(*     runs, each under the priorities of a fresh load of twtower.ml. The    *)
(*     thirteen needs lines before it, from Algebra/completelocal.ml to      *)
(*     FLT/twprimes.ml, name the files of each run that no other file        *)
(*     of the run loads: they add no file and only fix the order.            *)
(*   FLT/ecnotions.ml     ec_semistable_model, ec_mod_rep_irreducible.       *)
(*   FLT/qbarclosure.ml   qbar_setting.                                      *)
(*   FLT/adicresidue.ml   PADIC_INTEGER_RING_HOMOMORPHISM_EXISTS_            *)
(*                             COMPLETE.                                     *)
(* Where the fresh load of a line has no complex numbers yet, complex is put *)
(* last in the priorities. type_invention_error is switched off before every *)
(* needs line and put back after the last one. For its own text the file     *)
(* calls prioritize_int, _num, _real (real on top) with type_invention_error *)
(* on, and restores the interface and the flag at the end.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 20 theorems of this file are kept.  *)

let ml_frame_resdata_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Elliptic/ecindextwo.ml";;
(* The files that FLT/twtower.ml adds, in six runs under the numeral         *)
(* priorities of a fresh load of that file. The needs lines down to          *)
(* FLT/twprimes.ml add no file; they fix the order.                          *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "Algebra/cohenmacaulay.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
type_invention_error := false;;
needs "FLT/ordinary.ml";;
type_invention_error := false;;
needs "FLT/kummer.ml";;
type_invention_error := false;;
needs "FLT/localfield_units.ml";;
type_invention_error := false;;
needs "FLT/dvrextension.ml";;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_qbarp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_cyclo.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/twpresentationflat.ml";;
type_invention_error := false;;
needs "FLT/twprimes.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/twprimesq.ml";;
needs "FLT/qbarunram_reps.ml";;
(* The other files that the text cites, each under its own pin.              *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecnotions.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/adicresidue.ml";;
type_invention_error := ml_frame_resdata_saved_tie;;

let ml_frame_resdata_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A congruence to a natural number modulo a principal ideal (n) is carried  *)
(* along a ring homomorphism; modulo (p) in a ring of characteristic p it is *)
(* an equality.                                                              *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUB_OF_NUM_IN_IDEAL = prove
 (`!(r:A ring) (r':B ring) (f:A->B) x b n.
        ring_homomorphism(r,r') f /\ x IN ring_carrier r /\
        ring_sub r x (ring_of_num r b) IN ideal_generated r {ring_of_num r n}
        ==> ring_sub r' (f x) (ring_of_num r' b) IN
            ideal_generated r' {ring_of_num r' n}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_OF_NUM]) THEN
  MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
  MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_sub r (x:A) (ring_of_num r b) IN
    ideal_generated r {ring_of_num r n}` THEN
  SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Oddness passes to a base change.                                          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ODD_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N).
        ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_odd (k,l) h a r
        ==> galois_rep_odd (k,l) h b (\t. ring_matrix_map f (r t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_odd] THEN STRIP_TAC THEN
  X_GEN_TAC `c:B->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) c)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`; `(r:(B->B)->R^N^N) c`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
             MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]));;

(* ------------------------------------------------------------------------- *)
(* The properties of a representation that only see its values on the Galois *)
(* group: two maps that agree there share them. (The inertia groups lie in   *)
(* the Galois group.) GROUP_HOMOMORPHISM_EQ is the lemma for homomorphisms,  *)
(* GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_CHARPOLY_EQ the one for unipotence on  *)
(* inertia.                                                                  *)
(* ------------------------------------------------------------------------- *)

let INERTIA_GROUP_SUBSET_GALOIS_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) b Q.
        group_carrier(inertia_group (k,l) h b Q) SUBSET
        group_carrier(galois_group (k,l) h)`,
  REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]);;

let GALOIS_REP_ODD_AGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N) r'.
        (!t. t IN group_carrier(galois_group(k,l) h) ==> r' t = r t) /\
        galois_rep_odd (k,l) h a r
        ==> galois_rep_odd (k,l) h a r'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_odd] THEN STRIP_TAC THEN
  X_GEN_TAC `c:B->B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let RESIDUAL_GALOIS_REP_AGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N) r'.
        (!t. t IN group_carrier(galois_group(k,l) h) ==> r' t = r t) /\
        residual_galois_rep (k,l) h a r
        ==> residual_galois_rep (k,l) h a r'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[residual_galois_rep; galois_rep_finite_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `r:(B->B)->R^N^N` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> SUBST1_TAC(MATCH_MP th
     (ASSUME `(t:B->B) IN
              group_carrier(galois_group(k:A ring,l:B ring) h)`))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GALOIS_REP_UNRAMIFIED_AT_AGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (H:C group) (r:(B->B)->C) r' q.
        (!t. t IN group_carrier(galois_group(k,l) h) ==> r' t = r t)
        ==> (galois_rep_unramified_at (k,l) h H r' q <=>
             galois_rep_unramified_at (k,l) h H r q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_rep_unramified_at] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    INERTIA_GROUP_SUBSET_GALOIS_GROUP) THEN
  REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Absolute irreducibility of a matrix action only sees the values on the    *)
(* group (ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_IMAGE_SUPERSET).               *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_AGREE = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N) r'.
        field a /\ group_homomorphism (G,general_linear_group a) r' /\
        (!t. t IN group_carrier G ==> r' t = r t) /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:N)}) (matrix_action a r)
        ==> absolutely_irreducible_group_module a G
              (free_module a {i | i < dimindex(:N)}) (matrix_action a r')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:A ring`; `G:H group`; `G:H group`;
    `free_module (a:A ring) {i:num | i < dimindex(:N)}`;
    `matrix_action (a:A ring) (r:H->A^N^N)`;
    `matrix_action (a:A ring) (r':H->A^N^N)`]
   ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_IMAGE_SUPERSET) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT;
               GROUP_MODULE_MATRIX_ACTION] THEN
  X_GEN_TAC `t:H` THEN DISCH_TAC THEN EXISTS_TAC `t:H` THEN
  ASM_SIMP_TAC[matrix_action]);;

(* ------------------------------------------------------------------------- *)
(* A representation is unramified at q when its base change along a ring     *)
(* monomorphism is (the converse is GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE),   *)
(* and the characteristic polynomial of the identity matrix is (X - 1)^N.    *)
(* ------------------------------------------------------------------------- *)

let ML_RB_UNRAMIFIED_AT_MONOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N) q.
        ring_monomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_unramified_at (k,l) h (general_linear_group b)
          (\t. ring_matrix_map f (r t)) q
        ==> galois_rep_unramified_at (k,l) h (general_linear_group a) r q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `t:B->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `b:S ring`; `f:R->S`; `(r:(B->B)->R^N^N) t`;
    `ring_matrix_1 (a:R ring):R^N^N`] RING_MATRIX_MAP_INJECTIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `subring_generated (l:B ring) v`; `m:B->bool`]
      INERTIA_GROUP_SUBSET_GALOIS_GROUP) THEN
    ASM SET_TAC[];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let ML_RB_CHARPOLY_1 = prove
 (`!(a:A ring).
        ring_matrix_charpoly a (ring_matrix_1 a:A^N^N) =
        poly_pow a (poly_sub a (poly_var a one) (poly_const a (ring_1 a)))
                 (dimindex(:N))`,
  GEN_TAC THEN REWRITE_TAC[ring_matrix_charpoly] THEN
  MP_TAC(ISPECL [`a:A ring`; `1..dimindex(:N)`] RING_CHARPOLY_ID) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_CHARPOLY_EQ THEN
  SIMP_TAC[IN_NUMSEG; ring_matrix_1; LAMBDA_BETA]);;

(* ------------------------------------------------------------------------- *)
(* A representation of the Galois group of Q-bar that factors through the    *)
(* restriction to the maximal extension unramified outside S, on the Galois  *)
(* group G_S of that extension: it is a homomorphism there, and a discrete   *)
(* G_S-module when it has finite level                                       *)
(* (GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE and                         *)
(* GALOIS_REP_UNRAMIFIED_OUTSIDE_OPEN_KERNEL of FLT/twprimesq.ml,            *)
(* DISCRETE_GROUP_MODULE_MATRIX_ACTION).                                     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_UNRAMIFIED_OUTSIDE_DISCRETE_MATRIX_ACTION = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (k:K ring) (r:(A->A)->K^N^N).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,
           general_linear_group k) r /\
        galois_rep_finite_level (subfield_generated qb {},qb) I
          (general_linear_group k) r /\
        (!t. r t = r (\x. if x IN maximal_unramified_outside
                                   (subfield_generated qb {},qb) I Sp
                          then t x else x))
        ==> group_homomorphism
             (galois_group
               (subfield_generated qb {},
                subfield_generated qb
                 (maximal_unramified_outside
                   (subfield_generated qb {},qb) I Sp)) I,
              general_linear_group k) r /\
            discrete_group_module k
             (galois_group
               (subfield_generated qb {},
                subfield_generated qb
                 (maximal_unramified_outside
                   (subfield_generated qb {},qb) I Sp)) I)
             (krull_topology
               (subfield_generated qb {},
                subfield_generated qb
                 (maximal_unramified_outside
                   (subfield_generated qb {},qb) I Sp)) I)
             (free_module k {i | i < dimindex(:N)}) (matrix_action k r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o GSYM))))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_MATRIX_ACTION;
               TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
  MP_TAC(ISPECL [`qb:A ring`; `Sp:(A->bool)->bool`;
                 `general_linear_group (k:K ring):(K^N^N)group`;
                 `r:(A->A)->K^N^N`]
    GALOIS_REP_UNRAMIFIED_OUTSIDE_OPEN_KERNEL) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* For such a representation that is absolutely irreducible over a field,    *)
(* every G_S-endomorphism of the free module is a scalar                     *)
(* (QBAR_UNRAMIFIED_OUTSIDE_ABSOLUTELY_IRREDUCIBLE and                       *)
(* ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE_GROUP_MODULE).                     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_UNRAMIFIED_OUTSIDE_SCALAR_ENDOMORPHISMS = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (k:K ring) (r:(A->A)->K^N^N).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        field k /\
        group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,
           general_linear_group k) r /\
        galois_rep_absolutely_irreducible
          (subfield_generated qb {},qb) I k r /\
        (!t. r t = r (\x. if x IN maximal_unramified_outside
                                   (subfield_generated qb {},qb) I Sp
                          then t x else x))
        ==> !f. group_module_homomorphism k
                 (galois_group
                   (subfield_generated qb {},
                    subfield_generated qb
                     (maximal_unramified_outside
                       (subfield_generated qb {},qb) I Sp)) I)
                 (free_module k {i | i < dimindex(:N)},
                  free_module k {i | i < dimindex(:N)})
                 (matrix_action k r,matrix_action k r) f
                ==> ?lam. lam IN ring_carrier k /\
                          !y. y IN group_carrier
                                    (FST(free_module k
                                          {i | i < dimindex(:N)}))
                              ==> f y =
                                  SND(free_module k {i | i < dimindex(:N)})
                                     lam y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM)))))) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group
       (subfield_generated qb {},
        subfield_generated qb
         (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) I
           (Sp:(A->bool)->bool))) I,
      general_linear_group (k:K ring)) (r:(A->A)->K^N^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^N^N`;
                 `Sp:(A->bool)->bool`]
    QBAR_UNRAMIFIED_OUTSIDE_ABSOLUTELY_IRREDUCIBLE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_MATRIX_ACTION] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `galois_group
      (subfield_generated qb {},
       subfield_generated qb
        (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I
          (Sp:(A->bool)->bool))) I`;
    `FST(free_module (k:K ring) {i:num | i < dimindex(:N)})`;
    `SND(free_module (k:K ring) {i:num | i < dimindex(:N)})`;
    `matrix_action (k:K ring) (r:(A->A)->K^N^N)`]
   ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE_GROUP_MODULE) THEN
  ASM_SIMP_TAC[PAIR; FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a discrete representation of G_S (S finite) on a finite free module   *)
(* over a finite field of characteristic p, the first continuous cohomology  *)
(* of the adjoint module is a free module of finite rank: it is finite       *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_1 of FLT/twprimesq.ml,       *)
(* DISCRETE_GROUP_MODULE_ADJOINT, FINITE_HOM_MODULE), and a finite module    *)
(* over a field is free (FINITE_MODULE_ISOMORPHIC_FREE_MODULE).              *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_UNRAMIFIED_OUTSIDE_ADJOINT_COHOMOLOGY_1_FREE = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (k:K ring) p (r:(A->A)->K^N^N).
        algebraically_closed_field qb /\ ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE Sp /\ prime p /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k
         (galois_group
           (subfield_generated qb {},
            subfield_generated qb
             (maximal_unramified_outside
               (subfield_generated qb {},qb) I Sp)) I)
         (krull_topology
           (subfield_generated qb {},
            subfield_generated qb
             (maximal_unramified_outside
               (subfield_generated qb {},qb) I Sp)) I)
         (free_module k {i | i < dimindex(:N)}) (matrix_action k r)
        ==> ?d:num. isomorphic_module k
                 (group_continuous_cohomology
                   (galois_group
                     (subfield_generated qb {},
                      subfield_generated qb
                       (maximal_unramified_outside
                         (subfield_generated qb {},qb) I Sp)) I)
                   (krull_topology
                     (subfield_generated qb {},
                      subfield_generated qb
                       (maximal_unramified_outside
                         (subfield_generated qb {},qb) I Sp)) I)
                   (hom_module k
                     (free_module k {i | i < dimindex(:N)},
                      free_module k {i | i < dimindex(:N)}))
                   (hom_module_action
                     (galois_group
                       (subfield_generated qb {},
                        subfield_generated qb
                         (maximal_unramified_outside
                           (subfield_generated qb {},qb) I Sp)) I)
                     (free_module k {i | i < dimindex(:N)})
                     (matrix_action k r) (matrix_action k r))
                   1,
                  free_module k {i | i < d})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_MODULE_ISOMORPHIC_FREE_MODULE THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE
   [TAUT `(a /\ b /\ c ==> d) <=> (b ==> a /\ c ==> d)`]
   DISCRETE_GROUP_MODULE_ADJOINT)) THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; FINITE_FREE_MODULE;
               FINITE_NUMSEG_LT] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD];
    MATCH_MP_TAC FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_1 THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`qb:A ring`; `p:num`]
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN MESON_TAC[];
      MATCH_MP_TAC FINITE_HOM_MODULE THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE;
                   FINITE_NUMSEG_LT]]]);;

(* ------------------------------------------------------------------------- *)
(* The p-adic cyclotomic character does not change when a map is cut down to *)
(* the maximal extension unramified outside a set S that contains (p): the   *)
(* roots of unity of p-power order lie in that extension                     *)
(* (ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE and                             *)
(* CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION of                    *)
(* FLT/kummerfinite.ml, level by level). For every map g, not only for       *)
(* automorphisms.                                                            *)
(* ------------------------------------------------------------------------- *)

let LADIC_CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) p (t:A->A).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\
        ideal_generated (ring_of_integers(subfield_generated qb {}))
                        {ring_of_num qb p} IN Sp
        ==> ladic_cyclotomic_character qb p
              (\x. if x IN maximal_unramified_outside
                             (subfield_generated qb {},qb) I Sp
                   then t x else x) =
            ladic_cyclotomic_character qb p t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ladic_cyclotomic_character] THEN
  ABS_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
  ASM_CASES_TAC `n = 0` THENL
   [MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    UNDISCH_TAC `ring_pow qb (z:A) (p EXP n) = ring_1 qb` THEN
    ASM_SIMP_TAC[EXP; RING_POW_1] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_POW_ONE];
    MAP_EVERY EXISTS_TAC [`p:num`; `n:num`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The p-adic cyclotomic character with values in a ring l that is complete  *)
(* for an ideal J containing p: a map delta on ALL maps of the field, equal  *)
(* on a map and on its cut to the maximal extension unramified outside S,    *)
(* with values in l on the Galois group and congruent to c modulo (p^e)      *)
(* wherever the map raises the p^e-th roots of unity to the power c. It is   *)
(* the composite of ladic_cyclotomic_character with a ring homomorphism from *)
(* the p-adic integers (PADIC_INTEGER_RING_HOMOMORPHISM_EXISTS_COMPLETE of   *)
(* FLT/adicresidue.ml; LADIC_CYCLOTOMIC_CHARACTER_CONGRUENCE of              *)
(* FLT/galrepdeform.ml).                                                     *)
(* ------------------------------------------------------------------------- *)

let LADIC_CYCLOTOMIC_CHARACTER_COMPLETE_RING = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) p (l:L ring) J.
        algebraically_closed_field qb /\ ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\
        ideal_generated (ring_of_integers(subfield_generated qb {}))
                        {ring_of_num qb p} IN Sp /\
        ring_ideal l J /\ adically_complete l J /\ ring_of_num l p IN J
        ==> ?delta:(A->A)->L.
              (!f. delta (\x. if x IN maximal_unramified_outside
                                      (subfield_generated qb {},qb) I Sp
                              then f x else x) = delta f) /\
              (!f. f IN group_carrier
                         (galois_group(subfield_generated qb {},qb) I)
                   ==> delta f IN ring_carrier l) /\
              (!f e c.
                   f IN group_carrier
                         (galois_group(subfield_generated qb {},qb) I) /\
                   (!z. z IN ring_carrier qb /\
                        ring_pow qb z (p EXP e) = ring_1 qb
                        ==> f z = ring_pow qb z c)
                   ==> ring_sub l (delta f) (ring_of_num l c) IN
                       ideal_generated l {ring_of_num l (p EXP e)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `l:L ring`; `J:L->bool`]
    PADIC_INTEGER_RING_HOMOMORPHISM_EXISTS_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `hh:(num->int->bool)->L`) THEN
  SUBGOAL_THEN `integral_domain(qb:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?z:A. z IN ring_carrier qb /\ ring_order qb z = p EXP n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP n`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated qb {},qb) I)
        ==> ladic_cyclotomic_character (qb:A ring) p f IN
            ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `p:num`] LADIC_CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC
   `\f:A->A. (hh:(num->int->bool)->L)
             (ladic_cyclotomic_character (qb:A ring) p f)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC
      LADIC_CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `padic_integer_ring p` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUB_OF_NUM_IN_IDEAL THEN
    EXISTS_TAC `padic_integer_ring p` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
      `p:num`; `e:num`; `f:A->A`; `c:num`]
     LADIC_CYCLOTOMIC_CHARACTER_CONGRUENCE) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The representation on the p-torsion of the curve, over the field with p   *)
(* elements.                                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A basis of the p-torsion exists (EC_TORSION_BASIS_EXISTS for the integral *)
(* model over an algebraically closed field of characteristic 0).            *)
(* ------------------------------------------------------------------------- *)

let ML_RB_BASIS_EXISTS = prove
 (`!(qb:A ring) A1 A2 A3 A4 A6 p.
        qbar_setting qb /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p
        ==> ?P Q. ec_torsion_basis
                   (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                    ring_of_int qb A4,ring_of_int qb A6) p (P,Q)`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EC_TORSION_BASIS_EXISTS THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of Elliptic/ on ec_galois_rep at the prime subfield of qb    *)
(* with the inclusion and the integral model, in one statement: a residual   *)
(* representation, odd, absolutely irreducible on the Galois group           *)
(* (irreducible and odd: GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_          *)
(* IRREDUCIBLE) and on its subgroups of index 2 (semistable model:           *)
(* EC_GALOIS_REP_RESTRICT_INDEX_2), unramified at q exactly when the torsion *)
(* is, unipotent on inertia at every prime other than p, of cyclotomic       *)
(* determinant.                                                              *)
(* ------------------------------------------------------------------------- *)

let ML_RB_EC_REP = prove
 (`!(qb:A ring) A1 A2 A3 A4 A6 p P Q.
        qbar_setting qb /\ prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model (A1,A2,A3,A4,A6) /\
        ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
        ec_torsion_basis
          (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
           ring_of_int qb A4,ring_of_int qb A6) p (P,Q)
        ==> residual_galois_rep (subfield_generated qb {},qb) I
              (integer_mod_ring p)
              (ec_galois_rep
                (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                 ring_of_int qb A4,ring_of_int qb A6) p (P,Q)) /\
            galois_rep_odd (subfield_generated qb {},qb) I
              (integer_mod_ring p)
              (ec_galois_rep
                (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                 ring_of_int qb A4,ring_of_int qb A6) p (P,Q)) /\
            galois_rep_absolutely_irreducible
              (subfield_generated qb {},qb) I (integer_mod_ring p)
              (ec_galois_rep
                (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                 ring_of_int qb A4,ring_of_int qb A6) p (P,Q)) /\
            (!u. u subgroup_of galois_group(subfield_generated qb {},qb) I /\
                 {left_coset (galois_group(subfield_generated qb {},qb) I)
                             t u |
                  t | t IN group_carrier
                            (galois_group(subfield_generated qb {},qb) I)}
                 HAS_SIZE 2
                 ==> absolutely_irreducible_group_module (integer_mod_ring p)
                       (subgroup_generated
                         (galois_group(subfield_generated qb {},qb) I) u)
                       (free_module (integer_mod_ring p)
                                    {i | i < dimindex(:2)})
                       (matrix_action (integer_mod_ring p)
                         (ec_galois_rep
                           (qb,ring_of_int qb A1,ring_of_int qb A2,
                            ring_of_int qb A3,ring_of_int qb A4,
                            ring_of_int qb A6) p (P,Q)))) /\
            (!q. galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group(integer_mod_ring p))
                   (ec_galois_rep
                     (qb,ring_of_int qb A1,ring_of_int qb A2,
                      ring_of_int qb A3,ring_of_int qb A4,
                      ring_of_int qb A6) p (P,Q)) q <=>
                 ec_galois_unramified_at (subfield_generated qb {},qb) I
                   (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                    ring_of_int qb A4,ring_of_int qb A6) p q) /\
            (!q. prime q /\ ~(q = p)
                 ==> galois_rep_unipotent_on_inertia_at
                       (subfield_generated qb {},qb) I (integer_mod_ring p)
                       (ec_galois_rep
                         (qb,ring_of_int qb A1,ring_of_int qb A2,
                          ring_of_int qb A3,ring_of_int qb A4,
                          ring_of_int qb A6) p (P,Q)) q) /\
            galois_rep_det_cyclotomic (subfield_generated qb {},qb) I
              (integer_mod_ring p) {ring_0(integer_mod_ring p)}
              (ec_galois_rep
                (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                 ring_of_int qb A4,ring_of_int qb A6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[qbar_setting; ec_mod_rep_irreducible; ec_semistable_model] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
    `ring_of_int qb A1:A`; `ring_of_int qb A2:A`; `ring_of_int qb A3:A`;
    `ring_of_int qb A4:A`; `ring_of_int qb A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] th)))
   [EC_GALOIS_REP_RESIDUAL; EC_GALOIS_REP_ODD; EC_GALOIS_IRREDUCIBLE_REP;
    EC_GALOIS_UNRAMIFIED_AT_REP; EC_GALOIS_REP_DET_CYCLOTOMIC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN
    MATCH_MP_TAC GALOIS_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:(A->A)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_GALOIS_REP_RESTRICT_INDEX_2 THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_GALOIS_REP_UNIPOTENT_ON_INERTIA THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

(* ========================================================================= *)
(* The base change of a residual representation r0 of the Galois group of    *)
(* Q-bar along a monomorphism emb of fields, made to factor through the      *)
(* restriction to the maximal extension unramified outside S.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If r0 is unramified at the primes outside S there is a map r on ALL maps  *)
(* of the field with r g = emb (r0 g) on the Galois group and r g = r of the *)
(* cut of g to the maximal extension unramified outside S                    *)
(* (GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS_THROUGH of FLT/twtower.ml).        *)
(* It is a residual representation and a discrete module for the Galois      *)
(* group of that extension; it is odd, absolutely irreducible (then with     *)
(* scalar endomorphisms over that group), absolutely irreducible on the      *)
(* subgroups of index 2, unipotent on inertia at q when r0 is, and           *)
(* unramified at q exactly when r0 is.                                       *)
(* ------------------------------------------------------------------------- *)

let ml_rb_factor_tms =
 [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `a:R ring`;
  `k:K ring`; `emb:R->K`; `r0:(A->A)->R^N^N`];;

let ml_rb_factor_lam =
 `\t:A->A. ring_matrix_map (emb:R->K) ((r0:(A->A)->R^N^N) t)`;;

let ML_RB_FACTOR = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (Vq:num->A->bool) (M:num->A->bool)
    (a:R ring) (k:K ring) (emb:R->K) (r0:(A->A)->R^N^N).
        qbar_setting qb /\ field k /\ ring_monomorphism(a,k) emb /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
        residual_galois_rep (subfield_generated qb {},qb) I a r0 /\
        (!q. prime q /\
             ~(ideal_generated (ring_of_integers(subfield_generated qb {}))
                               {ring_of_num qb q} IN Sp)
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) r0 q)
        ==> ?r:(A->A)->K^N^N.
              (!t. t IN group_carrier
                         (galois_group(subfield_generated qb {},qb) I)
                   ==> r t = ring_matrix_map emb (r0 t)) /\
              (!t. r t = r (\x. if x IN maximal_unramified_outside
                                         (subfield_generated qb {},qb) I Sp
                                then t x else x)) /\
              residual_galois_rep (subfield_generated qb {},qb) I k r /\
              discrete_group_module k
               (galois_group
                 (subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I Sp)) I)
               (krull_topology
                 (subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I Sp)) I)
               (free_module k {i | i < dimindex(:N)}) (matrix_action k r) /\
              (galois_rep_odd (subfield_generated qb {},qb) I a r0
               ==> galois_rep_odd (subfield_generated qb {},qb) I k r) /\
              (galois_rep_absolutely_irreducible
                 (subfield_generated qb {},qb) I a r0
               ==> galois_rep_absolutely_irreducible
                     (subfield_generated qb {},qb) I k r /\
                   (!f. group_module_homomorphism k
                         (galois_group
                           (subfield_generated qb {},
                            subfield_generated qb
                             (maximal_unramified_outside
                               (subfield_generated qb {},qb) I Sp)) I)
                         (free_module k {i | i < dimindex(:N)},
                          free_module k {i | i < dimindex(:N)})
                         (matrix_action k r,matrix_action k r) f
                        ==> ?lam. lam IN ring_carrier k /\
                                  !y. y IN group_carrier
                                            (FST(free_module k
                                                  {i | i < dimindex(:N)}))
                                      ==> f y =
                                          SND(free_module k
                                               {i | i < dimindex(:N)})
                                             lam y)) /\
              ((!u. u subgroup_of
                    galois_group(subfield_generated qb {},qb) I /\
                    {left_coset
                       (galois_group(subfield_generated qb {},qb) I) t u |
                     t | t IN group_carrier
                               (galois_group(subfield_generated qb {},qb) I)}
                    HAS_SIZE 2
                    ==> absolutely_irreducible_group_module a
                          (subgroup_generated
                            (galois_group(subfield_generated qb {},qb) I) u)
                          (free_module a {i | i < dimindex(:N)})
                          (matrix_action a r0))
               ==> (!u. u subgroup_of
                        galois_group(subfield_generated qb {},qb) I /\
                        {left_coset
                           (galois_group(subfield_generated qb {},qb) I)
                           t u |
                         t | t IN group_carrier
                                   (galois_group
                                     (subfield_generated qb {},qb) I)}
                        HAS_SIZE 2
                        ==> absolutely_irreducible_group_module k
                              (subgroup_generated
                                (galois_group(subfield_generated qb {},qb) I)
                                u)
                              (free_module k {i | i < dimindex(:N)})
                              (matrix_action k r))) /\
              (!q. galois_rep_unramified_at (subfield_generated qb {},qb) I
                     (general_linear_group k) r q <=>
                   galois_rep_unramified_at (subfield_generated qb {},qb) I
                     (general_linear_group a) r0 q) /\
              (!q. galois_rep_unipotent_on_inertia_at
                     (subfield_generated qb {},qb) I a r0 q
                   ==> galois_rep_unipotent_on_inertia_at
                         (subfield_generated qb {},qb) I k r q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL ml_rb_factor_tms RESIDUAL_GALOIS_REP_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN
   `!q. prime q /\
        ~(ideal_generated (ring_of_integers(subfield_generated qb {}))
                          {ring_of_num (qb:A ring) q} IN (Sp:(A->bool)->bool))
        ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
              (general_linear_group (k:K ring))
              (\t:A->A. ring_matrix_map (emb:R->K)
                         ((r0:(A->A)->R^N^N) t)) q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL (ml_rb_factor_tms @ [`q:num`])
      GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `Vq:num->A->bool`; `M:num->A->bool`;
    `general_linear_group (k:K ring):(K^N^N)group`; ml_rb_factor_lam]
   GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS_THROUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(A->A)->K^N^N`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM))) THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `k:K ring`;
    ml_rb_factor_lam; `r:(A->A)->K^N^N`] RESIDUAL_GALOIS_REP_AGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `k:K ring`; `r:(A->A)->K^N^N`]
   GALOIS_REP_UNRAMIFIED_OUTSIDE_DISCRETE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `r:(A->A)->K^N^N` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL ml_rb_factor_tms GALOIS_REP_ODD_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `k:K ring`; ml_rb_factor_lam; `r:(A->A)->K^N^N`]
     GALOIS_REP_ODD_AGREE) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I
        (k:K ring) (r:(A->A)->K^N^N)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL ml_rb_factor_tms
        GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
      ASM_SIMP_TAC[GSYM TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING] THEN
      REWRITE_TAC[galois_rep_absolutely_irreducible] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `galois_group(subfield_generated (qb:A ring) {},qb) I`;
        ml_rb_factor_lam; `r:(A->A)->K^N^N`]
       ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_AGREE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_OUTSIDE_SCALAR_ENDOMORPHISMS THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL ml_rb_factor_tms
      GALOIS_REP_INDEX_2_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `u:(A->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `subgroup_generated
        (galois_group(subfield_generated (qb:A ring) {},qb) I)
        (u:(A->A)->bool)`;
      ml_rb_factor_lam; `r:(A->A)->K^N^N`]
     ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_AGREE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
    X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (qb:A ring) {},qb) I`;
      `u:(A->A)->bool`] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `general_linear_group (k:K ring):(K^N^N)group`;
      ml_rb_factor_lam; `r:(A->A)->K^N^N`; `q:num`]
     GALOIS_REP_UNRAMIFIED_AT_AGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL (ml_rb_factor_tms @ [`q:num`])
        ML_RB_UNRAMIFIED_AT_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL (ml_rb_factor_tms @ [`q:num`])
        GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (ml_rb_factor_tms @ [`q:num`])
      GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_CHARPOLY_EQ THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two terms for the proofs below: the Galois group of qb over its prime     *)
(* subfield, and the representation on the p-torsion for the basis (P,Q).    *)
(* ------------------------------------------------------------------------- *)

let ml_rb_gq_tm =
 `galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`;;

let ml_rb_curve_rep_tm =
 `ec_galois_rep
   (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
    ring_of_int qb A4,ring_of_int qb A6) p (P,Q)`;;

(* ========================================================================= *)
(* The residual data of the curve.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_RB_DATA. The setting: qb an algebraic closure of the rationals         *)
(* (qbar_setting), p an odd prime, an integral model of nonzero discriminant *)
(* that is semistable and has irreducible p-torsion; k a finite field of     *)
(* characteristic p with an embedding emb of the field with p elements such  *)
(* that every monic quadratic over that field splits in k; Smin the set of p *)
(* and the primes q other than p at which the p-torsion is ramified, S the   *)
(* set of the ideals (q), q in Smin; a place (V q,M q) of qb over every      *)
(* prime q; G', top', res the Galois group, the Krull topology and the       *)
(* restriction of the maximal extension unramified outside S. Then there is  *)
(* r on all maps of qb, equal on the Galois group to the base change of the  *)
(* representation on the p-torsion (for a basis P, Q), with the residual     *)
(* clauses of the R = T theorems of FLT/twtowerh1.ml (the antecedents        *)
(* on r of TAYLOR_WILES_R_EQ_T_QBAR_UNCOND_COMPATIBLE, in its text).         *)
(* ------------------------------------------------------------------------- *)

let ML_RB_DATA = prove
 (`!(qb:A ring) (k:K ring) p Sp Smin Vq M G' top' res emb A1 A2 A3 A4 A6.
     (qbar_setting qb /\
      prime p /\
      ~(p = 2) /\
      ~(ec_disc (integer_ring,A1,A2,A3,A4,A6) = &0) /\
      ec_semistable_model (A1,A2,A3,A4,A6) /\
      ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p) /\
     field k /\
     FINITE (ring_carrier k) /\
     ring_char k = p /\
     (ring_monomorphism (integer_mod_ring p,k) emb /\
      (!a b.
           a IN ring_carrier (integer_mod_ring p) /\
           b IN ring_carrier (integer_mod_ring p)
           ==> (?x y.
                    x IN ring_carrier k /\
                    y IN ring_carrier k /\
                    ring_add k x y = emb a /\
                    ring_mul k x y = emb b))) /\
     G' =
     galois_group
     (subfield_generated qb {},
      subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I Sp))
     I /\
     top' =
     krull_topology
     (subfield_generated qb {},
      subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I Sp))
     I /\
     res =
     (\f x.
          if x IN maximal_unramified_outside (subfield_generated qb {},qb) I Sp
          then f x
          else x) /\
     FINITE Sp /\
     ideal_generated (ring_of_integers (subfield_generated qb {}))
     {ring_of_num qb p} IN
     Sp /\
     FINITE Smin /\
     p IN Smin /\
     (!q.
          q IN Smin
          ==> prime q /\
              ideal_generated (ring_of_integers (subfield_generated qb {}))
              {ring_of_num qb q} IN
              Sp) /\
     (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
     (!P.
          P IN Sp
          ==> (?q.
                   q IN Smin /\
                   P =
                   ideal_generated
                   (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb q})) /\
     (!q.
          prime q /\ ~(q = p)
          ==> (q IN Smin <=>
               ~ec_galois_unramified_at (subfield_generated qb {},qb) I
                (qb,
                 ring_of_int qb A1,
                 ring_of_int qb A2,
                 ring_of_int qb A3,
                 ring_of_int qb A4,
                 ring_of_int qb A6)
                p
                q))
     ==> (?r:(A->A)->K^2^2.
              group_homomorphism
              (galois_group (subfield_generated qb {},qb) I,
               general_linear_group k)
              r /\
              galois_rep_odd (subfield_generated qb {},qb) I k r /\
              (!t. r t = r (res t)) /\
              residual_galois_rep (subfield_generated qb {},qb) I k r /\
              galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
              I
              k
              r /\
              (!t.
                   t IN
                   group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
                   ==> (?x y.
                            x IN ring_carrier k /\
                            y IN ring_carrier k /\
                            ring_matrix_trace k (r t) = ring_add k x y /\
                            ring_matrix_det k (r t) = ring_mul k x y)) /\
              (!u.
                  u subgroup_of galois_group (subfield_generated qb {},qb) I /\
                   {left_coset (galois_group (subfield_generated qb {},qb) I)
                    t
                    u | t | t IN
                            group_carrier
                       (galois_group (subfield_generated qb {},qb) I)} HAS_SIZE
                   2
                   ==> absolutely_irreducible_group_module k
                       (subgroup_generated
                        (galois_group (subfield_generated qb {},qb) I)
                       u)
                       (free_module k {i | i < dimindex (:2)})
                       (matrix_action k r)) /\
              (p = 3
               ==> ~(9 divides
                     CARD
                     (IMAGE (matrix_action k r)
                     (group_carrier
                     (galois_group (subfield_generated qb {},qb) I))))) /\
              (!q.
                   q IN Smin /\ ~(q = p)
                   ==> ~galois_rep_unramified_at (subfield_generated qb {},qb)
                        I
                        (general_linear_group k)
                        r
                        q /\
                       (!t.
                            t IN
                            group_carrier
                            (inertia_group (subfield_generated qb {},qb) I
                             (subring_generated qb (Vq q))
                            (M q))
                            ==> module_charpoly k (free_module k {i | i < 2})
                                (matrix_action k r t) =
                                poly_pow k
                                (poly_sub k (poly_var k one)
                                (poly_const k (ring_1 k)))
                                2)) /\
              discrete_group_module k G' top' (free_module k {i | i < 2})
              (matrix_action k r) /\
              (!f.
                   group_module_homomorphism k G'
                   (free_module k {i | i < 2},free_module k {i | i < 2})
                   (matrix_action k r,matrix_action k r)
                   f
                   ==> (?lam.
                            lam IN ring_carrier k /\
                            (!y.
                                 y IN
                                 group_carrier
                                 (FST (free_module k {i | i < 2}))
                                 ==> f y =
                                    SND (free_module k {i | i < 2}) lam y))) /\
              (?d:num.
                   isomorphic_module k
                   (group_continuous_cohomology G' top'
                    (hom_module k
                    (free_module k {i | i < 2},free_module k {i | i < 2}))
                    (hom_module_action G' (free_module k {i | i < 2})
                     (matrix_action k r)
                    (matrix_action k r))
                    1,
                    free_module k {i | i < d})) /\
              (?P Q.
                   ec_torsion_basis
                   (qb,
                    ring_of_int qb A1,
                    ring_of_int qb A2,
                    ring_of_int qb A3,
                    ring_of_int qb A4,
                    ring_of_int qb A6)
                   p
                   (P,Q) /\
                   (!t.
                        t IN
                        group_carrier
                        (galois_group (subfield_generated qb {},qb) I)
                        ==> r t =
                            ring_matrix_map emb
                            (ec_galois_rep
                             (qb,
                              ring_of_int qb A1,
                              ring_of_int qb A2,
                              ring_of_int qb A3,
                              ring_of_int qb A4,
                              ring_of_int qb A6)
                             p
                             (P,Q)
                            t))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["qbar"; "pp"; "p2"; "disc"; "sst"; "irr"; "fk"; "fink"; "chk";
         "mono"; "quad"; "Geq"; "topeq"; "reseq"; "finS"; "pS"; "finSmin";
         "pSmin"; "sminS"; "places"; "cover"; "ram"] (CONJUNCTS th))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  BETA_TAC THEN
  USE_THEN "qbar" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "mono"
   (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`]
   ML_RB_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
   (X_CHOOSE_THEN `Q:(A#A)option` (LABEL_TAC "basis"))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] ML_RB_EC_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["res0"; "odd0"; "abs0"; "idx0"; "unr0"; "unip0"; "det0"]
        (CONJUNCTS th))) THEN
  USE_THEN "res0"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `Vq:num->A->bool`; `M:num->A->bool`;
    `integer_mod_ring p`; `k:K ring`; `emb:int->K`; ml_rb_curve_rep_tm]
   ML_RB_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q:num = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q IN (Smin:num->bool))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "sminS" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
        (ASSUME `q IN (Smin:num->bool)`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ram" (fun th -> MP_TAC(MATCH_MP th
      (CONJ (ASSUME `prime q`) (ASSUME `~(q:num = p)`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(A->A)->K^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "ag")
     (CONJUNCTS_THEN2 (LABEL_TAC "rs" o GSYM) STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  EXISTS_TAC `r:(A->A)->K^2^2` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:A->A` THEN
    USE_THEN "rs" (fun th -> ACCEPT_TAC(SYM(SPEC `t:A->A` th)));
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [ml_rb_gq_tm; `integer_mod_ring p`; ml_rb_curve_rep_tm; `t:A->A`]
     GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun gth -> USE_THEN "ag" (fun th ->
      REWRITE_TAC[MATCH_MP th gth])) THEN
    MP_TAC(ISPECL
     [`integer_mod_ring p`; `k:K ring`; `emb:int->K`;
      mk_comb(ml_rb_curve_rep_tm,`t:A->A`)] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL
     [`integer_mod_ring p`; `k:K ring`; `emb:int->K`;
      mk_comb(ml_rb_curve_rep_tm,`t:A->A`)] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    USE_THEN "quad" (MP_TAC o SPECL
     [mk_comb(`ring_matrix_trace (integer_mod_ring p):int^2^2->int`,
              mk_comb(ml_rb_curve_rep_tm,`t:A->A`));
      mk_comb(`ring_matrix_det (integer_mod_ring p):int^2^2->int`,
              mk_comb(ml_rb_curve_rep_tm,`t:A->A`))]) THEN
    REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:K` (X_CHOOSE_THEN `y:K`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`x:K`; `y:K`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [ml_rb_gq_tm; `integer_mod_ring 3`; `k:K ring`; `emb:int->K`;
      vsubst [`3`,`p:num`] ml_rb_curve_rep_tm; `r:(A->A)->K^2^2`]
     MATRIX_ACTION_BASE_CHANGE_F3_IMAGE_NOT_9) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; ARITH_EQ] THEN
    SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime q` ASSUME_TAC THENL
     [USE_THEN "sminS" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th
        (ASSUME `q IN (Smin:num->bool)`))));
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "ram" (fun th -> MP_TAC(MATCH_MP th
        (CONJ (ASSUME `prime q`) (ASSUME `~(q:num = p)`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `galois_rep_unipotent_on_inertia_at (subfield_generated qb {},qb) I
        (k:K ring) (r:(A->A)->K^2^2) q`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "unip0" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(Vq:num->A->bool) q`; `(M:num->A->bool) q`; `t:A->A`]) THEN
    USE_THEN "places" (fun th ->
      ASM_REWRITE_TAC[MATCH_MP th (ASSUME `prime q`)]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `r:(A->A)->K^2^2`; `t:A->A`]
      MODULE_TRACE_DET_CHARPOLY_MATRIX_ACTION) THEN
    REWRITE_TAC[DIMINDEX_2] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING];
        MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
        EXISTS_TAC ml_rb_gq_tm THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
          `subring_generated (qb:A ring) ((Vq:num->A->bool) q)`;
          `(M:num->A->bool) q`] INERTIA_GROUP_SUBSET_GALOIS_GROUP) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> ASM_REWRITE_TAC
       [CONJUNCT2(CONJUNCT2 th); ML_RB_CHARPOLY_1; DIMINDEX_2])];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`qb:A ring`; `Sp:(A->bool)->bool`; `k:K ring`; `p:num`;
      `r:(A->A)->K^2^2`]
     GALOIS_REP_UNRAMIFIED_OUTSIDE_ADJOINT_COHOMOLOGY_1_FREE)) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`P:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as they were before the text of this file.     *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_frame_resdata_saved_interface;;
type_invention_error := ml_frame_resdata_saved_tie;;
