(* ========================================================================= *)
(* The nonvanishing of the Whittaker function of a nonzero member of a class *)
(* space at a point of the form emb(y) g1, y in GL2 of the infinite adeles   *)
(* and g1 in the finite adelic group with components 1 at the primes outside *)
(* the bad set s (Langlands-Tunnell).                                        *)
(*                                                                           *)
(*   RS_WHITTAKER_NONZERO_BASE  for a number field k, a level U with the bad *)
(*       set s that contains the primes dividing the different, and a member *)
(*       f of a class space at (U,s) that is not 0: there are g1 in the      *)
(*       finite adelic subgroup of GL2 of the adeles with component 1 at     *)
(*       every nonzero prime outside s and y in GL2 of the infinite adeles   *)
(*       with cbd_whittaker k f (emb(y) g1) not 0 (emb = arch_gl_embedding   *)
(*       k).                                                                 *)
(*                                                                           *)
(* Route. Write W = cbd_whittaker k f, fge = finite_gl_embedding k, and for  *)
(* a matrix over the finite adeles "component at P" for its image under      *)
(* x |-> x P. If W vanishes at all points emb(y) g1, it vanishes on GL2 of   *)
(* the adeles (RSWA_WHITTAKER_REDUCE), against RS_WHITTAKER_NONZERO:         *)
(*  (1) gx = emb(y) fge(qf) with y the infinite and qf the finite part of    *)
(*      gx (RSWA_ARCH_FINITE_SPLIT).                                         *)
(*  (2) qf = m1 m2 c over the finite adeles, where m1 has the components of  *)
(*      qf at the primes of s and 1 elsewhere, m2 is upper triangular with   *)
(*      components 1 at s, and c is in finite_level_zero with components 1   *)
(*      at s (FINITE_ADELE_GL2_IWASAWA_OUTSIDE: the local Iwasawa            *)
(*      decomposition at the finitely many primes outside s where qf is not  *)
(*      integral, assembled by FINITE_ADELE_MATRIX_FAMILY as in the proof of *)
(*      FINITE_ADELE_GL2_IWASAWA, FLT/automorphic.ml).                       *)
(*  (3) fge(c) lies in U (the clause of cbd_level on the elements that are   *)
(*      integral and 1 at s), so W(gx) = W(gp fge(m2)) with gp = emb(y)      *)
(*      fge(m1) by RS_WHITTAKER_INVARIANT.                                   *)
(*  (4) Elements with disjoint supports commute (RSWA_DISJOINT_COMMUTE), and *)
(*      fge(m2) = [r t, r x; 0, r] with ideles r, t and an adele x, so       *)
(*      W(fge(m2) gp) = xc r * psi x * W(d(t) gp) by RS_WHITTAKER_CENTRE and *)
(*      RS_WHITTAKER_UNIPOTENT (RSWA_WHITTAKER_UPPER), and d(t) gp =         *)
(*      gp d(t).                                                             *)
(*  (5) RS_WHITTAKER_IDELE_FACTORIZATION gives                               *)
(*      W(gp d(t)) = W(gp d(t')) * a finite product, t' = idele_part_at k s  *)
(*      t; t is 1 at the infinite places and at s, so t' = 1 and W(gp d(t')) *)
(*      = W(gp) = 0.                                                         *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)

let cbd_rs_whittaker_base_saved_tie = !type_invention_error;;
(* The laws of the Whittaker function and the lemmas RSWA_...                *)
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
(* RS_WHITTAKER_IDELE_FACTORIZATION and the lemmas RSWB_IDELE_PART_ONE,      *)
(* RSWB_LOCAL_AT_DIAG.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_rs_unramified.ml";;
(* RSO_LOCAL_AT_MAP (loaded by the line above already).                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_orthtranslates.ml";;
type_invention_error := true;;

let cbd_rs_whittaker_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations of three types, for this file only (removed at its end):    *)
(* the adeles of k, the finite adeles, and the elements of the fraction      *)
(* field of the completion of the integers of k at a prime.                  *)

new_type_abbrev("rswa_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rswa_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("rswa_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* The three operations of the general linear group as matrix operations     *)
(* (clauses of GENERAL_LINEAR_GROUP), and identities of groups for it, with  *)
(* the conditions on the carrier discharged from the assumptions.            *)

let rswa_gl_id = CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)
and rswa_gl_inv = CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
and rswa_gl_mul = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));;

let RSWA_GL_GROUP_TAC (tm:term) : tactic =
  let th = GROUP_RULE tm in
  REWRITE_TAC[GSYM rswa_gl_id; GSYM rswa_gl_inv; GSYM rswa_gl_mul] THEN
  (MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));;

(* The labelled assumption lab (a statement !x. hyp ==> concl) at the term   *)
(* tm: its hypothesis is proved by rewriting with the assumptions, the       *)
(* conclusion is passed on. (ASM_REWRITE_TAC after MP_TAC of an instance of  *)
(* an assumption would rewrite the instance to T.)                           *)

let RSWA_USE_TAC (lab:string) (tm:term) (ttac:thm_tactic) : tactic =
  USE_THEN lab (fun th ->
    let th' = SPEC tm th in
    SUBGOAL_THEN (lhand(concl th')) (fun hth -> ttac (MP th' hth)) THENL
     [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A sequence with two given initial values and a two-step recursion         *)
(* exists.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RECURSION_TWO_STEP_EXISTS = prove
 (`!(c0:A) (c1:A) (h:A->A->A).
        ?u. u 0 = c0 /\ u 1 = c1 /\ !n. u(n + 2) = h (u(n + 1)) (u n)`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `pr:num->A#A` STRIP_ASSUME_TAC
   (prove_recursive_functions_exist num_RECURSION
     `(pr 0 = ((c0:A),(c1:A))) /\
      (!n. pr(SUC n) = (SND(pr n),(h:A->A->A) (SND(pr n)) (FST(pr n))))`) THEN
  EXISTS_TAC `\n. FST((pr:num->A#A) n)` THEN
  REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n) /\ n + 1 = SUC n`; ONE] THEN
  ASM_REWRITE_TAC[]);;

(* Two cancellations in the general linear group.                            *)

let RSWA_GL_CANCEL_1 = prove
 (`!(r:B ring) (x:B^N^N).
        x IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r (ring_matrix_inv r (ring_matrix_1 r))
              (ring_matrix_mul r (ring_matrix_inv r x) x) =
            ring_matrix_1 r`,
  REPEAT STRIP_TAC THEN
  RSWA_GL_GROUP_TAC
   `group_mul G (group_inv G (group_id G))
      (group_mul G (group_inv G x) x) = group_id (G:C group)`);;

let RSWA_GL_CANCEL_2 = prove
 (`!(r:B ring) (b:B^N^N) u.
        b IN group_carrier(general_linear_group r) /\
        u IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r (ring_matrix_inv r b)
              (ring_matrix_mul r (ring_matrix_inv r (ring_matrix_1 r))
                 (ring_matrix_mul r b u)) = u`,
  REPEAT STRIP_TAC THEN
  RSWA_GL_GROUP_TAC
   `group_mul G (group_inv G b)
      (group_mul G (group_inv G (group_id G)) (group_mul G b u)) =
    (u:C)`);;

(* ------------------------------------------------------------------------- *)
(* Two local lemmas of FINITE_ADELE_GL2_IWASAWA (FLT/automorphic.ml) at      *)
(* top level: the Iwasawa decomposition over the fraction field of a         *)
(* discrete valuation ring with upper triangular factor 1 for integral       *)
(* elements, and the integrality of the entries of an image of an integral   *)
(* invertible matrix and of its inverse.                                     *)
(* ------------------------------------------------------------------------- *)

let RSWA_LOCAL_IWASAWA = prove
 (`!(r:B ring) (kq:C ring) (h:B->C) (m:C^2^2).
        DVR r /\ field_of_fractions(r,kq) h /\
        m IN group_carrier(general_linear_group kq)
        ==> ?b u. b IN group_carrier(general_linear_group kq) /\
                  b$2$1 = ring_0 kq /\
                  u IN IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group r)) /\
                  m = ring_matrix_mul kq b u /\
                  (b = ring_matrix_1 kq \/
                   ~(m IN IMAGE (ring_matrix_map h)
                                (group_carrier(general_linear_group r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(m:C^2^2) IN IMAGE (ring_matrix_map (h:B->C))
                   (group_carrier(general_linear_group r))` THEN
  ASM_REWRITE_TAC[] THENL
   [MAP_EVERY EXISTS_TAC [`ring_matrix_1 kq:C^2^2`; `m:C^2^2`] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_1;
                    RING_MATRIX_DET_1; RING_UNIT_1] THEN
    CONJ_TAC THENL
     [SIMP_TAC[ring_matrix_1; LAMBDA_BETA; DIMINDEX_2; ARITH];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
      UNDISCH_TAC `(m:C^2^2) IN group_carrier(general_linear_group kq)` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
    MATCH_MP_TAC GL2_IWASAWA_DECOMPOSITION THEN ASM_REWRITE_TAC[]]);;

let RSWA_GL_IMAGE_INTEGRAL = prove
 (`!(r:B ring) (kq:C ring) (h:B->C) (u:C^2^2).
        ring_homomorphism(r,kq) h /\
        u IN IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))
        ==> u IN group_carrier(general_linear_group kq) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> u$i$j IN IMAGE h (ring_carrier r) /\
                       (ring_matrix_inv kq u)$i$j IN
                       IMAGE h (ring_carrier r))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B^2^2`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:B ring`; `kq:C ring`; `h:B->C`; `x:B^2^2`]
    RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP) THEN
  MP_TAC(ISPECL [`r:B ring`; `kq:C ring`; `h:B->C`; `x:B^2^2`]
    RING_MATRIX_MAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
  REPEAT STRIP_TAC THENL
   [EXISTS_TAC `(x:B^2^2)$i$j`;
    EXISTS_TAC `(ring_matrix_inv r x:B^2^2)$i$j`] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; RING_MATRIX_COMPONENT_2;
               RING_MATRIX_INV]);;

(* ------------------------------------------------------------------------- *)
(* A family of invertible 2 x 2 matrices over the fraction fields of the     *)
(* completions at the nonzero primes of r that is the identity at almost all *)
(* primes is the family of components of an element of GL2 of the finite     *)
(* adeles (with the entries given by the family).                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_GL2_FAMILY = prove
 (`!(r:A ring) (M:(A->bool)->rswa_lf^2^2).
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> M P IN group_carrier(general_linear_group
                         (fraction_ring(adic_completion_ring r P)))) /\
        FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                    ~(M P = ring_matrix_1
                             (fraction_ring(adic_completion_ring r P)))}
        ==> ?m:rswa_fa^2^2.
              m IN group_carrier(general_linear_group(finite_adele_ring r)) /\
              (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                     ==> m$i$j = RESTRICTION {P | prime_ideal r P /\
                                                  ~(P = {ring_0 r})}
                                             (\P. (M P)$i$j)) /\
              (!P. prime_ideal r P /\ ~(P = {ring_0 r})
                   ==> ring_matrix_map (\x. x P) m = M P)`,
  let matrix_inv_one = prove
   (`!r:B ring. ring_matrix_inv r (ring_matrix_1 r:B^N^N) = ring_matrix_1 r`,
    GEN_TAC THEN
    MP_TAC(ISPEC `general_linear_group(r:B ring):(B^N^N)group`
      GROUP_INV_ID) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:(A->bool)->rswa_lf^2^2`]
    FINITE_ADELE_MATRIX_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `m:rswa_fa^2^2` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `\P. ring_matrix_inv (fraction_ring(adic_completion_ring (r:A ring) P))
          ((M:(A->bool)->rswa_lf^2^2) P)`]
    FINITE_ADELE_MATRIX_FAMILY) THEN
  BETA_TAC THEN REWRITE_TAC[RING_MATRIX_INV] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
           ~((M:(A->bool)->rswa_lf^2^2) P =
             ring_matrix_1 (fraction_ring(adic_completion_ring r P)))}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[matrix_inv_one];
    DISCH_THEN(X_CHOOSE_THEN `m1:rswa_fa^2^2` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `m:rswa_fa^2^2` THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC ADELICGL2_RING_UNIT_DET_RINV THEN
  EXISTS_TAC `m1:rswa_fa^2^2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `r:A ring` ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_1; ADELICGL2_EVAL_MATRIX;
               RING_MATRIX_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa decomposition of GL2 of the finite adeles of a Dedekind       *)
(* domain r outside a finite set s of nonzero primes: qf = m1 m2 c with m1   *)
(* the components of qf at s (1 elsewhere), m2 upper triangular with         *)
(* components 1 at s, and c in finite_level_zero with components 1 at s.     *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_GL2_IWASAWA_OUTSIDE = prove
 (`!(r:A ring) (s:(A->bool)->bool) (qf:rswa_fa^2^2).
        dedekind_domain r /\ FINITE s /\
        (!P. P IN s ==> prime_ideal r P /\ ~(P = {ring_0 r})) /\
        qf IN group_carrier(general_linear_group(finite_adele_ring r))
        ==> ?m1 m2 c.
              m1 IN group_carrier(general_linear_group(finite_adele_ring r)) /\
              m2 IN group_carrier(general_linear_group(finite_adele_ring r)) /\
              c IN finite_level_zero r (ring_carrier r) /\
              qf = ring_matrix_mul (finite_adele_ring r) m1
                     (ring_matrix_mul (finite_adele_ring r) m2 c) /\
              m2$2$1 = ring_0(finite_adele_ring r) /\
              (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(P IN s)
                   ==> ring_matrix_map (\x. x P) m1 =
                       ring_matrix_1
                         (fraction_ring(adic_completion_ring r P))) /\
              (!P. P IN s
                   ==> ring_matrix_map (\x. x P) m2 =
                       ring_matrix_1
                         (fraction_ring(adic_completion_ring r P)) /\
                       ring_matrix_map (\x. x P) c =
                       ring_matrix_1
                         (fraction_ring(adic_completion_ring r P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
               ~(ring_matrix_map (\x. x P) (qf:rswa_fa^2^2) IN
                 IMAGE (ring_matrix_map
                         (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a}))
                       (group_carrier(general_linear_group
                         (adic_completion_ring r P))))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
           ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> (ring_matrix_map (\x. x P) (qf:rswa_fa^2^2))$i$j IN
                       IMAGE (ring_fractionate (adic_completion_ring r P)
                               {a | ring_regular (adic_completion_ring r P) a})
                             (ring_carrier(adic_completion_ring r P)))} UNION
      {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
           ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> (ring_matrix_map (\x. x P)
                         (ring_matrix_inv (finite_adele_ring r) qf))$i$j IN
                       IMAGE (ring_fractionate (adic_completion_ring r P)
                               {a | ring_regular (adic_completion_ring r P) a})
                             (ring_carrier(adic_completion_ring r P)))}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
      MATCH_MP_TAC FINITE_ADELE_RING_MATRIX_NONINTEGRAL_PLACES THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
      ASM_REWRITE_TAC[RING_MATRIX_INV];
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[FINITE_ADELE_GL2_EVAL] THEN
      MP_TAC(ISPECL
       [`adic_completion_ring (r:A ring) Q`;
        `fraction_ring(adic_completion_ring (r:A ring) Q)`;
        `ring_fractionate (adic_completion_ring (r:A ring) Q)
          {a | ring_regular (adic_completion_ring r Q) a}`;
        `ring_matrix_map (\x:rswa_fa. x Q) (qf:rswa_fa^2^2)`]
       GENERAL_LINEAR_GROUP_2_INTEGRAL_ENTRIES_IMAGE) THEN
      ASM_SIMP_TAC[FINITE_ADELE_GL2_EVAL; RING_MONOMORPHISM_FRACTIONATE] THEN
      SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})
        ==> ?b u. b IN group_carrier(general_linear_group
                         (fraction_ring(adic_completion_ring r P))) /\
                  b$2$1 = ring_0(fraction_ring(adic_completion_ring r P)) /\
                  u IN IMAGE (ring_matrix_map
                               (ring_fractionate (adic_completion_ring r P)
                                {a | ring_regular (adic_completion_ring r P)
                                       a}))
                             (group_carrier(general_linear_group
                               (adic_completion_ring r P))) /\
                  ring_matrix_map (\x. x P) (qf:rswa_fa^2^2) =
                  ring_matrix_mul (fraction_ring(adic_completion_ring r P))
                   b u /\
                  (b = ring_matrix_1
                        (fraction_ring(adic_completion_ring r P)) \/
                   ~(ring_matrix_map (\x. x P) qf IN
                     IMAGE (ring_matrix_map
                             (ring_fractionate (adic_completion_ring r P)
                              {a | ring_regular (adic_completion_ring r P) a}))
                           (group_carrier(general_linear_group
                             (adic_completion_ring r P)))))`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC RSWA_LOCAL_IWASAWA THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
                 FINITE_ADELE_GL2_EVAL];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `bl:(A->bool)->rswa_lf^2^2`
     (X_CHOOSE_THEN `ul:(A->bool)->rswa_lf^2^2` (LABEL_TAC "loc")))] THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
               ~((bl:(A->bool)->rswa_lf^2^2) P =
                 ring_matrix_1 (fraction_ring(adic_completion_ring r P)))}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `Q:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "loc" (MP_TAC o SPEC `Q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})
        ==> (if P IN s
             then ring_matrix_1 (fraction_ring(adic_completion_ring r P))
             else (ul:(A->bool)->rswa_lf^2^2) P) IN
            group_carrier(general_linear_group
                           (fraction_ring(adic_completion_ring r P))) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> (if P IN s
                        then ring_matrix_1
                              (fraction_ring(adic_completion_ring r P))
                        else ul P)$i$j IN
                       IMAGE (ring_fractionate (adic_completion_ring r P)
                               {a | ring_regular (adic_completion_ring r P) a})
                             (ring_carrier(adic_completion_ring r P)) /\
                       (ring_matrix_inv
                         (fraction_ring(adic_completion_ring r P))
                         (if P IN s
                          then ring_matrix_1
                                (fraction_ring(adic_completion_ring r P))
                          else ul P))$i$j IN
                       IMAGE (ring_fractionate (adic_completion_ring r P)
                               {a | ring_regular (adic_completion_ring r P) a})
                             (ring_carrier(adic_completion_ring r P)))`
  (LABEL_TAC "int") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RSWA_GL_IMAGE_INTEGRAL THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
             RING_MONOMORPHISM_FRACTIONATE] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_matrix_1 (adic_completion_ring (r:A ring) P):
        (num->A->bool)^2^2` THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_1] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
      SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_FRACTIONATE];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\P. if P IN s
         then ring_matrix_map (\x:rswa_fa. x P) (qf:rswa_fa^2^2)
         else ring_matrix_1
               (fraction_ring(adic_completion_ring (r:A ring) P))`]
   FINITE_ADELE_GL2_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[FINITE_ADELE_GL2_EVAL;
                   IN_GENERAL_LINEAR_GROUP_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `Q:A->bool` THEN
      ASM_CASES_TAC `(Q:A->bool) IN s` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `m1:rswa_fa^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "c1"))))] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\P. if P IN s
         then ring_matrix_1
               (fraction_ring(adic_completion_ring (r:A ring) P))
         else (bl:(A->bool)->rswa_lf^2^2) P`]
   FINITE_ADELE_GL2_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_1];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
             ~((bl:(A->bool)->rswa_lf^2^2) P =
               ring_matrix_1 (fraction_ring(adic_completion_ring r P)))}` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN
      ASM_CASES_TAC `(Q:A->bool) IN s` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `m2:rswa_fa^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "e2") (LABEL_TAC "c2"))))] THEN
  MP_TAC(ISPEC
   `general_linear_group(finite_adele_ring (r:A ring)):(rswa_fa^2^2)group`
   GROUP_INV) THEN
  MP_TAC(ISPEC
   `general_linear_group(finite_adele_ring (r:A ring)):(rswa_fa^2^2)group`
   GROUP_MUL) THEN
  REWRITE_TAC[rswa_gl_inv; rswa_gl_mul] THEN
  DISCH_THEN(LABEL_TAC "gmul") THEN DISCH_THEN(LABEL_TAC "ginv") THEN
  SUBGOAL_THEN
   `?c:rswa_fa^2^2.
        c IN group_carrier
              (general_linear_group(finite_adele_ring (r:A ring))) /\
        (qf:rswa_fa^2^2) =
        ring_matrix_mul (finite_adele_ring r) (m1:rswa_fa^2^2)
          (ring_matrix_mul (finite_adele_ring r) (m2:rswa_fa^2^2) c) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> ring_matrix_map (\x. x P) c =
                 if P IN s
                 then ring_matrix_1 (fraction_ring(adic_completion_ring r P))
                 else (ul:(A->bool)->rswa_lf^2^2) P)`
  (X_CHOOSE_THEN `c:rswa_fa^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "qeq" o SYM) (LABEL_TAC "cc")))) THENL
   [EXISTS_TAC
     `ring_matrix_mul (finite_adele_ring (r:A ring))
        (ring_matrix_inv (finite_adele_ring r) m2)
        (ring_matrix_mul (finite_adele_ring r)
           (ring_matrix_inv (finite_adele_ring r) m1)
           (qf:rswa_fa^2^2))` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      RSWA_GL_GROUP_TAC
       `x = group_mul G a (group_mul G b
              (group_mul G (group_inv G b)
                 (group_mul G (group_inv G a) (x:C))))`;
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "loc" (fun loc ->
        ASM_SIMP_TAC[ADELICGL2_EVAL_MATRIX; FINITE_ADELE_GL2_EVAL;
                     RING_MATRIX_INV; RING_MATRIX_MUL;
                     GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THENL
         [MATCH_MP_TAC RSWA_GL_CANCEL_1 THEN
          ASM_SIMP_TAC[FINITE_ADELE_GL2_EVAL];
          MP_TAC(SPEC `P:A->bool` loc) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th ->
            ASSUME_TAC(CONJUNCT1 th) THEN
            SUBST1_TAC(el 3 (CONJUNCTS th))) THEN
          MATCH_MP_TAC RSWA_GL_CANCEL_2 THEN ASM_REWRITE_TAC[] THEN
          RSWA_USE_TAC "int" `P:A->bool` MP_TAC THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[]])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:rswa_fa^2^2) IN finite_level_zero (r:A ring) (ring_carrier r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[finite_level_zero; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC FINITE_LEVEL_ZERO_MATRIX_LOCAL THEN
    ASM_SIMP_TAC[RING_MATRIX_INV; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
                 FINITE_ADELE_GL2_EVAL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`m1:rswa_fa^2^2`; `m2:rswa_fa^2^2`; `c:rswa_fa^2^2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "e2" (fun th -> SIMP_TAC[th; ARITH]) THEN
    REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [SIMP_TAC[ring_matrix_1; LAMBDA_BETA; DIMINDEX_2; ARITH];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* GL2 of the adeles: infinite and finite part, components at the primes,    *)
(* elements with disjoint supports.                                          *)
(* ========================================================================= *)

(* The component at a prime of an adelic matrix (local_at) as a matrix map,  *)
(* in a second form (the first is RSO_LOCAL_AT_MAP of                        *)
(* FLT/cbd_rs_orthtranslates.ml).                                            *)

let RSWA_LOCAL_AT_MAP_ALT = prove
 (`!(k:A ring) P (gx:rswa_ad^2^2).
        local_at k P gx = ring_matrix_map (\x. SND x P) gx`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[local_at; ring_matrix_map; CART_EQ; LAMBDA_BETA]);;

(* x |-> the component of the finite part of x at P is a ring homomorphism   *)
(* from the adeles to the fraction field of the completion at P.             *)

let RSWA_LOCAL_HOM = prove
 (`!(k:A ring) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ring_homomorphism
             (adele_ring k,
              fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (\x. SND x P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:rswa_ad. SND x (P:A->bool)) = (\y:rswa_fa. y P) o SND`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `finite_adele_ring(ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND] THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* The embedding of GL2 of the infinite adeles: its parts, and it lands in   *)
(* GL2 of the adeles.                                                        *)

let RSWA_ARCH_EMBEDDING_COMPONENTS = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        ring_matrix_map FST (arch_gl_embedding k y) = y /\
        ring_matrix_map SND (arch_gl_embedding k y) =
        ring_matrix_1 (finite_adele_ring(ring_of_integers k))`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; arch_gl_embedding;
           ring_matrix_1]);;

let RSWA_ARCH_EMBEDDING_IN_GL = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_gl_embedding k y IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_matrix (infinite_adele_ring (k:A ring))
                  (y:((A->complex)->complex)^2^2)` THEN
    SIMP_TAC[ring_matrix; arch_gl_embedding; LAMBDA_BETA; adele_ring;
             PROD_RING; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1];
    REWRITE_TAC[adele_ring] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_PROD_RING] THEN
    REWRITE_TAC[RSWA_ARCH_EMBEDDING_COMPONENTS; RING_UNIT_PROD_RING;
                RING_MATRIX_DET_1; RING_UNIT_1] THEN
    ASM_REWRITE_TAC[]]);;

(* An element of GL2 of the adeles is the product of the embeddings of its   *)
(* infinite part and of its finite part.                                     *)

let RSWA_ARCH_FINITE_SPLIT = prove
 (`!(k:A ring) (gx:rswa_ad^2^2).
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_map FST gx IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            ring_matrix_map SND gx IN
            group_carrier(general_linear_group
              (finite_adele_ring(ring_of_integers k))) /\
            gx = ring_matrix_mul (adele_ring k)
                   (arch_gl_embedding k (ring_matrix_map FST gx))
                   (finite_gl_embedding k (ring_matrix_map SND gx))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (gx:rswa_ad^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELICGL2_SND_GL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSWA_ARCH_EMBEDDING_IN_GL) THEN
  GEN_REWRITE_TAC I [RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; ADELICGL2_FGE_RING_MATRIX;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
               RSWA_ARCH_EMBEDDING_COMPONENTS; FINITE_GL_EMBEDDING_COMPONENTS;
               RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID]);;

(* Elements of GL2 of the adeles with disjoint supports commute: a in the    *)
(* finite adelic subgroup with components 1 at the primes of s, b with       *)
(* components 1 at the primes outside s.                                     *)

let RSWA_DISJOINT_COMMUTE = prove
 (`!(k:A ring) (s:(A->bool)->bool) (a:rswa_ad^2^2) (b:rswa_ad^2^2).
        number_field k /\
        a IN finite_adelic_gl_subgroup k /\
        b IN group_carrier(general_linear_group(adele_ring k)) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN s
             ==> local_at k P a =
                 ring_matrix_1 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) P))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> local_at k P b =
                 ring_matrix_1 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring k) a b =
            ring_matrix_mul (adele_ring k) b a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_FINITE_ADELIC_GL_SUBGROUP; RSO_LOCAL_AT_MAP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:rswa_ad^2^2`] RSWA_ARCH_FINITE_SPLIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:rswa_ad^2^2`] RSWA_ARCH_FINITE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  GEN_REWRITE_TAC I [RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
               RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID] THEN
  MATCH_MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP) THEN
  REWRITE_TAC[RING_MATRIX_MUL; RING_OF_INTEGERS] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADELICGL2_EVAL_MATRIX; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
               RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `P:A->bool`;
    `ring_matrix_map SND (a:rswa_ad^2^2):rswa_fa^2^2`]
   FINITE_ADELE_GL2_EVAL) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `P:A->bool`;
    `ring_matrix_map SND (b:rswa_ad^2^2):rswa_fa^2^2`]
   FINITE_ADELE_GL2_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX o
             CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX o
             CONJUNCT1) THEN
  ASM_CASES_TAC `(P:A->bool) IN s` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID]);;

(* ========================================================================= *)
(* The Whittaker function under an upper triangular matrix on the left; the  *)
(* s-part of an idele that is 1 at the infinite places and at s; the finite  *)
(* integral elements with components 1 at s lie in the level.                *)
(* ========================================================================= *)

(* W(f, [r t, r x; 0, r] gx) = xc r * psi x * W(f, d(t) gx).                 *)

let RSWA_WHITTAKER_UPPER = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f (gx:rswa_ad^2^2) r t x.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (adele_ring k) r /\ ring_unit (adele_ring k) t /\
        x IN ring_carrier(adele_ring k)
        ==> cbd_whittaker k f
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_mul (adele_ring k) r t)
                            (ring_mul (adele_ring k) r x)
                            (ring_0(adele_ring k)) r) gx) =
            xc r * standard_adelic_character k x *
            cbd_whittaker k f
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) gx)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(r:rswa_ad) IN ring_carrier(adele_ring (k:A ring)) /\
    (t:rswa_ad) IN ring_carrier(adele_ring k) /\
    ring_matrix (adele_ring k) (gx:rswa_ad^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_mul (adele_ring (k:A ring)) r t)
              (ring_mul (adele_ring k) r x) (ring_0(adele_ring k)) r =
    ring_matrix_mul (adele_ring k)
      (ring_mat2 r (ring_0(adele_ring k)) (ring_0(adele_ring k)) r)
      (ring_matrix_mul (adele_ring k)
        (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                   (ring_1(adele_ring k)))
        (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                   (ring_1(adele_ring k))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
                 RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_ADD_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k))) (gx:rswa_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[THWH_GL2_FACTS; IN_GENERAL_LINEAR_GROUP_MAT2_DIAG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (ring_matrix_mul (adele_ring k)
        (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                   (ring_1(adele_ring k))) (gx:rswa_ad^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[THWH_UNIPOTENT_FACTS]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MAT2; RING_MATRIX_MUL;
               RING_0; RING_1] THEN
  RSWA_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   RS_WHITTAKER_CENTRE MP_TAC THEN
  RSWA_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   RS_WHITTAKER_UNIPOTENT MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* A matrix over the finite adeles in finite_level_zero with components 1   *)
(* at the primes of s: its embedding lies in the level.                      *)

let RSWA_LEVEL_OUTSIDE = prove
 (`!(k:A ring) s (U:rswa_ad^2^2->bool) (c:rswa_fa^2^2).
        cbd_level k s U /\
        c IN finite_level_zero (ring_of_integers k)
                               (ring_carrier(ring_of_integers k)) /\
        (!P. P IN s
             ==> ring_matrix_map (\x. x P) c =
                 ring_matrix_1 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)))
        ==> finite_gl_embedding k c IN U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MATCH_MP_TAC o el 5 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `(c:rswa_fa^2^2) IN
    group_carrier(general_linear_group
      (finite_adele_ring(ring_of_integers (k:A ring))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:rswa_fa^2^2) IN
      finite_level_zero (ring_of_integers (k:A ring))
                        (ring_carrier(ring_of_integers k))` THEN
    SIMP_TAC[finite_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring) (c:rswa_fa^2^2) IN
    finite_adelic_gl_subgroup k`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[adelic_level_zero; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `finite_gl_embedding (k:A ring) (c:rswa_fa^2^2) IN
      finite_adelic_gl_subgroup k` THEN
    SIMP_TAC[IN_FINITE_ADELIC_GL_SUBGROUP];
    ASM_REWRITE_TAC[REWRITE_RULE[ring_matrix_map]
                     FINITE_GL_EMBEDDING_COMPONENTS];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RSO_LOCAL_AT_MAP; FINITE_GL_EMBEDDING_COMPONENTS;
                 rswa_gl_id]]);;

(* ========================================================================= *)
(* Helpers for the reduction: embedded finite matrices, the base points      *)
(* emb(y) fge(m1), diagonal matrices of ideles.                              *)
(* ========================================================================= *)

(* A table is a triple of a triple and two further components.               *)

let RSWA_TABLE_TRIPLE = prove
 (`!p:(A#B#C)#D#E. ?a b c d e. p = ((a,b,c),d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

(* The embedding of an invertible matrix over the finite adeles.             *)

let RSWA_FGE_IN_GL = prove
 (`!(k:A ring) (m:rswa_fa^2^2).
        m IN group_carrier
              (general_linear_group(finite_adele_ring(ring_of_integers k)))
        ==> finite_gl_embedding k m IN finite_adelic_gl_subgroup k /\
            finite_gl_embedding k m IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[IN_FINITE_ADELIC_GL_SUBGROUP]]);;

let RSWA_LOCAL_AT_FGE = prove
 (`!(k:A ring) P (m:rswa_fa^2^2).
        local_at k P (finite_gl_embedding k m) =
        ring_matrix_map (\x. x P) m`,
  REWRITE_TAC[RSO_LOCAL_AT_MAP; FINITE_GL_EMBEDDING_COMPONENTS]);;

(* The point emb(y) fge(m1): in GL2 of the adeles, with the components of m1 *)
(* at the primes.                                                            *)

let RSWA_BASE_POINT = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2) (m1:rswa_fa^2^2).
        y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        m1 IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers k)))
        ==> ring_matrix_mul (adele_ring k) (arch_gl_embedding k y)
              (finite_gl_embedding k m1) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (!P. local_at k P
                   (ring_matrix_mul (adele_ring k) (arch_gl_embedding k y)
                      (finite_gl_embedding k m1)) =
                 ring_matrix_map (\x. x P) m1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSWA_ARCH_EMBEDDING_IN_GL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_FGE_IN_GL) THEN
  ASM_SIMP_TAC[THWH_GL2_FACTS; RSO_LOCAL_AT_MAP;
               ADELICGL2_FST_SND_MATRIX;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
               RSWA_ARCH_EMBEDDING_COMPONENTS; FINITE_GL_EMBEDDING_COMPONENTS;
               RING_MATRIX_MUL_LID]);;

(* The diagonal matrix d(t) of an idele t that is 1 at the infinite places:  *)
(* in the finite adelic subgroup (its components: RSWB_LOCAL_AT_DIAG).       *)

let RSWA_DIAG_FINITE = prove
 (`!(k:A ring) (t:rswa_ad).
        ring_unit (adele_ring k) t /\ FST t = ring_1(infinite_adele_ring k)
        ==> ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)) IN
            finite_adelic_gl_subgroup k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_FINITE_ADELIC_GL_SUBGROUP;
               IN_GENERAL_LINEAR_GROUP_MAT2_DIAG] THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_1_MAT2; adele_ring;
                  PROD_RING]);;

(* The embedding of an upper triangular matrix m2 over the finite adeles     *)
(* with components 1 at the primes of s is [r t, r x; 0, r] with ideles r, t *)
(* and an adele x, where t is 1 at the infinite places and at the primes of  *)
(* s.                                                                        *)

let RSWA_FGE_UPPER = prove
 (`!(k:A ring) (s:(A->bool)->bool) (m2:rswa_fa^2^2).
        number_field k /\
        m2 IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
        m2$2$1 = ring_0(finite_adele_ring(ring_of_integers k)) /\
        (!P. P IN s
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. P IN s
             ==> ring_matrix_map (\x. x P) m2 =
                 ring_matrix_1 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)))
        ==> ?r t x.
              ring_unit (adele_ring k) r /\ ring_unit (adele_ring k) t /\
              x IN ring_carrier(adele_ring k) /\
              finite_gl_embedding k m2 =
              ring_mat2 (ring_mul (adele_ring k) r t)
                        (ring_mul (adele_ring k) r x)
                        (ring_0(adele_ring k)) r /\
              FST t = ring_1(infinite_adele_ring k) /\
              (!P. P IN s
                   ==> SND t P =
                       ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> ((m2:rswa_fa^2^2)$1$1) P =
            ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers (k:A ring)) P)) /\
            (m2$2$2) P =
            ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) P))`
  (LABEL_TAC "ent") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(AP_TERM `\m:rswa_lf^2^2. m$1$1` th) THEN
      MP_TAC(AP_TERM `\m:rswa_lf^2^2. m$2$2` th)) THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; ring_matrix_1; LAMBDA_BETA;
             DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSWA_FGE_IN_GL) THEN
  SUBGOAL_THEN
   `(finite_gl_embedding (k:A ring) (m2:rswa_fa^2^2))$2$1 =
    ring_0(adele_ring k) /\
    FST((finite_gl_embedding k m2)$1$1) = ring_1(infinite_adele_ring k) /\
    FST((finite_gl_embedding k m2)$2$2) = ring_1(infinite_adele_ring k) /\
    SND((finite_gl_embedding k m2)$1$1) = m2$1$1 /\
    SND((finite_gl_embedding k m2)$2$2) = m2$2$2`
  MP_TAC THENL
   [ASM_SIMP_TAC[finite_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPEC `finite_gl_embedding (k:A ring) (m2:rswa_fa^2^2)`
    RING_MAT2_EXPAND) THEN
  ABBREV_TAC
   `bm:rswa_ad^2^2 = finite_gl_embedding (k:A ring) (m2:rswa_fa^2^2)` THEN
  ABBREV_TAC `p:rswa_ad = (bm:rswa_ad^2^2)$1$1` THEN
  ABBREV_TAC `q:rswa_ad = (bm:rswa_ad^2^2)$1$2` THEN
  ABBREV_TAC `r:rswa_ad = (bm:rswa_ad^2^2)$2$2` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(p:rswa_ad) IN ring_carrier(adele_ring (k:A ring)) /\
    ring_unit (adele_ring k) (ring_inv (adele_ring k) (r:rswa_ad)) /\
    ring_inv (adele_ring k) r IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_INV; RING_INV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`r:rswa_ad`;
    `ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) r)
              (p:rswa_ad)`;
    `ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) r)
              (q:rswa_ad)`] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL; RING_MAT2_EQ; RING_MUL_ASSOC;
               RING_MUL_RINV; RING_MUL_LID] THEN
  CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM adele_ring]
     (ISPECL [`infinite_adele_ring(k:A ring)`;
              `finite_adele_ring(ring_of_integers(k:A ring))`]
             RING_HOMOMORPHISM_FST)) THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_INV th;
                   RING_INV_1; RING_MUL_LID; RING_1]);
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWA_LOCAL_HOM) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   BETA_RULE(MATCH_MP RING_HOMOMORPHISM_INV th);
                   RING_INV_1; RING_MUL_LID; RING_1])]);;

(* ========================================================================= *)
(* The reduction: if the Whittaker function of a member vanishes at the      *)
(* points emb(y) g1 (g1 finite with components 1 outside s), it vanishes on  *)
(* GL2 of the adeles.                                                        *)
(* ========================================================================= *)

let RSWA_WHITTAKER_REDUCE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             number_field_different (subfield_generated k {},k) I SUBSET P
             ==> P IN s) /\
        (!(g1:rswa_ad^2^2) y.
             g1 IN finite_adelic_gl_subgroup k /\
             (!P. (prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k})) /\
                  ~(P IN s)
                  ==> local_at k P g1 =
                      group_id(general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)))) /\
             y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> cbd_whittaker k f
                   (ring_matrix_mul (adele_ring k)
                      (arch_gl_embedding k y) g1) = Cx(&0))
        ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                 ==> cbd_whittaker k f gx = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "van" (last cs)) THEN
  X_GEN_TAC `gx:rswa_ad^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE (s:(A->bool)->bool) /\
    (!P. P IN s
         ==> prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s (U:rswa_ad^2^2->bool)` THEN
    REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:rswa_ad^2^2`] RSWA_ARCH_FINITE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y = ring_matrix_map FST (gx:rswa_ad^2^2)` THEN
  ABBREV_TAC `qf = ring_matrix_map SND (gx:rswa_ad^2^2)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `s:(A->bool)->bool`; `qf:rswa_fa^2^2`]
   FINITE_ADELE_GL2_IWASAWA_OUTSIDE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:rswa_fa^2^2`
   (X_CHOOSE_THEN `m2:rswa_fa^2^2`
     (X_CHOOSE_THEN `c:rswa_fa^2^2` (fun th ->
        match CONJUNCTS th with
          [h1;h2;h3;h4;h5;h6;h7] ->
            MAP_EVERY ASSUME_TAC [h1;h2;h3] THEN SUBST1_TAC h4 THEN
            LABEL_TAC "ut" h5 THEN LABEL_TAC "m1o" h6 THEN
            LABEL_TAC "m2s" h7
        | _ -> failwith "RSWA_WHITTAKER_REDUCE")))) THEN
  SUBGOAL_THEN
   `(c:rswa_fa^2^2) IN
    group_carrier(general_linear_group
      (finite_adele_ring(ring_of_integers (k:A ring))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:rswa_fa^2^2) IN
      finite_level_zero (ring_of_integers (k:A ring))
                        (ring_carrier(ring_of_integers k))` THEN
    SIMP_TAC[finite_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring) (c:rswa_fa^2^2) IN
    (U:rswa_ad^2^2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWA_LEVEL_OUTSIDE THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m2:rswa_fa^2^2`] RSWA_FGE_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `y:((A->complex)->complex)^2^2`; `m1:rswa_fa^2^2`]
   RSWA_BASE_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSWA_ARCH_EMBEDDING_IN_GL) THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_MUL; RING_MATRIX_MUL;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
               ADELICGL2_FGE_RING_MATRIX] THEN
  ABBREV_TAC
   `gp = ring_matrix_mul (adele_ring (k:A ring)) (arch_gl_embedding k y)
           (finite_gl_embedding k (m1:rswa_fa^2^2))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gp:rswa_ad^2^2)
      (finite_gl_embedding k (m2:rswa_fa^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[THWH_GL2_FACTS]; ALL_TAC] THEN
  RSWA_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   RS_WHITTAKER_INVARIANT (fun th ->
     MP_TAC(ISPECL
      [`ring_matrix_mul (adele_ring (k:A ring)) (gp:rswa_ad^2^2)
          (finite_gl_embedding k (m2:rswa_fa^2^2))`;
       `finite_gl_embedding (k:A ring) (c:rswa_fa^2^2)`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `finite_gl_embedding (k:A ring) (m2:rswa_fa^2^2)`; `gp:rswa_ad^2^2`]
   RSWA_DISJOINT_COMMUTE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RSWA_LOCAL_AT_FGE]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `m2:rswa_fa^2^2`]
    RSWA_FGE_UPPER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:rswa_ad`
   (X_CHOOSE_THEN `t:rswa_ad`
     (X_CHOOSE_THEN `x:rswa_ad` (fun th ->
        match CONJUNCTS th with
          [u1;u2;u3;u4;u5;u6] ->
            MAP_EVERY ASSUME_TAC [u1;u2;u3] THEN SUBST1_TAC u4 THEN
            ASSUME_TAC u5 THEN LABEL_TAC "ts" u6
        | _ -> failwith "RSWA_WHITTAKER_REDUCE")))) THEN
  RSWA_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"; "gp";
    "r"; "t"; "x"] RSWA_WHITTAKER_UPPER MP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `ring_mat2 (t:rswa_ad) (ring_0(adele_ring (k:A ring)))
               (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `gp:rswa_ad^2^2`] RSWA_DISJOINT_COMMUTE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RSWA_DIAG_FINITE; RSWB_LOCAL_AT_DIAG; RING_MATRIX_1_MAT2];
    DISCH_THEN SUBST1_TAC] THEN
  RSWA_INST_TAC ["tb"] RSWA_TABLE_TRIPLE
   (X_CHOOSE_THEN `N:A->bool` (X_CHOOSE_THEN `a:(A->bool)->complex`
     (X_CHOOSE_THEN `b:(A->bool)->complex`
       (X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
         (X_CHOOSE_THEN
           `ac:(((A->complex)->complex)^2^2->complex)->complex`
           SUBST_ALL_TAC))))) THEN
  MP_TAC(GEN `P:A->bool` (ISPECL
   [`Cx(&1)`; `(a:(A->bool)->complex) P`;
    `\(u:complex) (v:complex). (a:(A->bool)->complex) P * u - b P * v`]
   RECURSION_TWO_STEP_EXISTS)) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `hs:(A->bool)->num->complex`) THEN
  RSWA_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b";
    "chi"; "ac"; "f"; "gp"; "t"; "hs"]
   RS_WHITTAKER_IDELE_FACTORIZATION MP_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[rswa_gl_id]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `t:rswa_ad`]
    RSWB_IDELE_PART_ONE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_RID; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  SUBGOAL_THEN `cbd_whittaker (k:A ring) f (gp:rswa_ad^2^2) = Cx(&0)`
  SUBST1_TAC THENL
   [EXPAND_TAC "gp" THEN USE_THEN "van" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RSWA_FGE_IN_GL; RSWA_LOCAL_AT_FGE; rswa_gl_id];
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]]);;

(* ========================================================================= *)
(* The nonvanishing at a point emb(y) g1.                                    *)
(* ========================================================================= *)

let RS_WHITTAKER_NONZERO_BASE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             number_field_different (subfield_generated k {},k) I SUBSET P
             ==> P IN s) /\
        ~(f = (\gx. Cx(&0)))
        ==> ?(g1:rswa_ad^2^2) y.
              g1 IN finite_adelic_gl_subgroup k /\
              (!P. (prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k})) /\
                   ~(P IN s)
                   ==> local_at k P g1 =
                       group_id(general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P)))) /\
              y IN group_carrier
                    (general_linear_group(infinite_adele_ring k)) /\
              ~(cbd_whittaker k f
                  (ring_matrix_mul (adele_ring k)
                     (arch_gl_embedding k y) g1) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ c /\ ~d) <=> a /\ b /\ c ==> d`]) THEN
  RSWA_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   (REWRITE_RULE[GSYM cbd_box_measure; GSYM cbd_whittaker]
      RS_WHITTAKER_NONZERO) MP_TAC THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
  MATCH_MP_TAC RSWA_WHITTAKER_REDUCE THEN
  RSWA_EXISTS_TAC ["alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* flag for invented type variables are restored.                            *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "rswa_ad";;
remove_type_abbrev "rswa_fa";;
remove_type_abbrev "rswa_lf";;

the_interface := cbd_rs_whittaker_base_saved_interface;;
type_invention_error := cbd_rs_whittaker_base_saved_tie;;
