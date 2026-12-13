(* ========================================================================= *)
(* Split matching at the archimedean places, part 1: the Theta model.        *)
(*                                                                           *)
(* For a Galois extension l of a number field k of prime degree n + 2 with   *)
(* an archimedean algebra embedding iota and a non-identity Galois element   *)
(* sg, the n + 2 conjugates by the powers of sg give a ring isomorphism      *)
(* Theta from the infinite adeles of l onto the tuples of infinite adeles of *)
(* k (SPM_THETA_RING_ISO); its GL_2 form is a group isomorphism and a        *)
(* homeomorphism with diagonal and shift formulas (SPM_THETA_GL_ISO,         *)
(* SPM_THETA_GL_DIAG, SPM_THETA_GL_SHIFT, SPM_THETA_GL_HOMEO). Haar          *)
(* measures: the product of Haar measures on the tuple group, the Theta      *)
(* pushforward of a Haar measure as a positive multiple, null sets and local *)
(* group facts (SPM_PI_MEASURE_HAAR, SPM_THETA_HAAR_SCALAR,                  *)
(* SPM_LOCAL_GROUP_FACTS).                                                   *)
(*                                                                           *)
(* These are inputs of the split matching at the archimedean places, which   *)
(* is not done here; its statement and the assembly follow in a later file.  *)
(*                                                                           *)
(* The loads run with type_invention_error off (archtypes.ml needs order);   *)
(* it is set back on before the theorems of this file.                       *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/casimirshift.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adele_haarinf.ml";;
type_invention_error := true;;

let SPM_EMB_OVER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg f.
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     f IN complex_embeddings k
     ==> RESTRICTION (ring_carrier l) (\x. iota (sg x) f) IN
         complex_embeddings l /\
         RESTRICTION (ring_carrier k)
           (RESTRICTION (ring_carrier l) (\x. iota (sg x) f) o h) = f`,
  REWRITE_TAC[arch_algebra_embedding; GALOIS_GROUP; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
       THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(\z:(A->complex)->complex. z f) o
        (iota:B->(A->complex)->complex) o
                (sg:B->B)` THEN
    SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_MESON_TAC[ring_automorphism; RING_AUTOMORPHISM_IMP_ENDOMORPHISM;
                  ring_endomorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[infinite_adele_map; RESTRICTION];
      RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
      ASM_MESON_TAC[EXTENSIONAL; IN_ELIM_THM]]]);;

(* j |-> e_j(f) is injective on 0..SUC n *)
let SPM_EMB_INJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg f n i j.
     field l /\ finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     f IN complex_embeddings k /\ i <= SUC n /\ j <= SUC n /\
     RESTRICTION (ring_carrier l)
       (\x. iota (group_pow (galois_group(k,l) h) sg i x) f) =
     RESTRICTION (ring_carrier l)
       (\x. iota (group_pow (galois_group(k,l) h) sg j x) f)
     ==> i = j`,
  let lemma = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg f n i d.
       field l /\ finite_extension(k,l) h /\ galois_extension(k,l) h /\
       extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
       ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
       sg IN group_carrier(galois_group(k,l) h) /\
       ~(sg = group_id(galois_group(k,l) h)) /\
       f IN complex_embeddings k /\ i + d <= SUC n /\
       (!x. x IN ring_carrier l
            ==> iota (group_pow (galois_group(k,l) h) sg i x) f =
                iota (group_pow (galois_group(k,l) h) sg (i + d) x) f)
       ==> d = 0`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `G = galois_group(k:A ring,l:B ring) (h:A->B)` THEN STRIP_TAC
        THEN
    ABBREV_TAC `a = group_pow G (sg:B->B) i` THEN
    ABBREV_TAC `b = group_pow G (sg:B->B) d` THEN
    SUBGOAL_THEN `(a:B->B) IN group_carrier G /\ (b:B->B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (sg:B->B) (i + d) = group_mul G a b`
    SUBST_ALL_TAC THENL [ASM_SMT_TAC[GROUP_POW_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,complex_ring)
        (\y:B. (iota:B->(A->complex)->complex) y f)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `infinite_adele_ring(k:A ring)`;
                     `complex_ring`; `iota:B->(A->complex)->complex`;
                     `\z:(A->complex)->complex. z f`]
        RING_HOMOMORPHISM_COMPOSE) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[arch_algebra_embedding]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:B->B. c IN group_carrier G
               ==> (!x. x IN ring_carrier l ==> c x IN ring_carrier l) /\
                   (!x. ~(x IN ring_carrier l) ==> c x = x)`
    ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
      SMT_TAC[permutes; PERMUTES_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(group_mul G a b:B->B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN ring_carrier l ==> (a:B->B) x = group_mul G a b x`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `complex_ring`;
                     `\y:B. (iota:B->(A->complex)->complex) y f`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1(l:B ring)`) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
        ASM_SIMP_TAC[RING_1; COMPLEX_RING_CLAUSES] THEN
        CONV_TAC COMPLEX_RING;
        RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism]) THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2) THEN
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G a (b:B->B) = a` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
      ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `b:B->B = group_id G` MP_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RID; GROUP_ID]; ALL_TAC] THEN
    EXPAND_TAC "b" THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    SUBGOAL_THEN `group_element_order G (sg:B->B) = n + 2` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:(B->B)group`; `sg:B->B`]
        GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
      SUBGOAL_THEN `FINITE(group_carrier G:(B->B)->bool) /\
                    CARD(group_carrier G:(B->B)->bool) = n + 2`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "G" THEN ASM_SMT_TAC[CARD_GALOIS_GROUP_LE;
                                          GALOIS_EXTENSION_EQ_CARD];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime]) THEN
      ASM_SMT_TAC[GROUP_ELEMENT_ORDER_EQ_1];
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `i:num <= j \/ j <= i`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(i + d = i <=> d = 0) /\ (i = i + d <=> d = 0)`] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                        `iota:B->(A->complex)->complex`; `sg:B->B`;
                        `f:A->complex`; `n:num`] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
  REWRITE_TAC[RESTRICTION] THEN ASM_SMT_TAC[]);;

(* e_s(conj f) = conj o e_s(f) *)
let SPM_EMB_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) s f.
     arch_algebra_embedding (k,l) h iota /\
     s IN group_carrier(galois_group(k,l) h) /\
     f IN complex_embeddings k
     ==> RESTRICTION (ring_carrier l)
           (\x. iota (s x) (RESTRICTION (ring_carrier k) (cnj o f))) =
         RESTRICTION (ring_carrier l)
           (cnj o RESTRICTION (ring_carrier l) (\x. iota (s x) f))`,
  REWRITE_TAC[arch_algebra_embedding; IN_GALOIS_GROUP] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(iota:B->(A->complex)->complex) ((s:B->B) x) IN
    ring_carrier(infinite_adele_ring k)`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; PERMUTES_IN_IMAGE];
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* Pullback along a conj-equivariant map of embeddings is a ring
   homomorphism of infinite adele rings (as
   RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT) *)
let SPM_ADELE_PULLBACK_HOM = prove
 (`!(k:A ring) (l:B ring) (p:(A->complex)->(B->complex)).
     (!f. f IN complex_embeddings k
          ==> p f IN complex_embeddings l /\
              p (RESTRICTION (ring_carrier k) (cnj o f)) =
              RESTRICTION (ring_carrier l) (cnj o p f))
     ==> ring_homomorphism(infinite_adele_ring l,infinite_adele_ring k)
           (\z. RESTRICTION (complex_embeddings k) (\f. z (p f)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; INFINITE_ADELE_RING] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
  X_GEN_TAC `z:(B->complex)->complex` THEN STRIP_TAC THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* Theta is a ring homomorphism into the product ring *)
let SPM_THETA_RING_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h)
     ==> ring_homomorphism
           (infinite_adele_ring l,
            product_ring (0..SUC n) (\j. infinite_adele_ring k))
           (\z. RESTRICTION (0..SUC n)
                  (\j. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg j x) f)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
     `\f:A->complex. RESTRICTION (ring_carrier l)
        (\x. (iota:B->(A->complex)->complex)
               (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                  (sg:B->B) j x) f)`]
    SPM_ADELE_PULLBACK_HOM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `iota:B->(A->complex)->complex`;
                     `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                        (sg:B->B) j`; `f:A->complex`] SPM_EMB_OVER) THEN
      ASM_SIMP_TAC[GROUP_POW];
      MATCH_MP_TAC SPM_EMB_CNJ THEN EXISTS_TAC `h:A->B` THEN
      ASM_SIMP_TAC[GROUP_POW]];
    REWRITE_TAC[RESTRICTION]]);;

let SPM_EMB_COVER =
  let SPM_EMB_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg f n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     f IN complex_embeddings k
     ==> {g | g IN complex_embeddings l /\
              RESTRICTION (ring_carrier k) (g o h) = f} =
         IMAGE (\j. RESTRICTION (ring_carrier l)
                      (\x. iota (group_pow (galois_group(k,l) h) sg j x) f))
               (0..SUC n)`,
  let emb_above = prove
   (`!(h:A->B) k l gk.
          number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
          gk IN complex_embeddings k
          ==> {g | g IN complex_embeddings l /\
                   RESTRICTION (ring_carrier k) (g o h) = gk}
              HAS_SIZE extension_degree (k,l) h`,
    (* ANT/infinite_places.ml *)
    ACCEPT_TAC COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE) in
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:A->complex`]
      emb_above) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN BETA_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`;
                   `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                      (sg:B->B) j`; `f:A->complex`] SPM_EMB_OVER) THEN
    ASM_SIMP_TAC[GROUP_POW];
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:A->complex`]
      emb_above) THEN
    ASM_SIMP_TAC[HAS_SIZE] THEN DISCH_THEN(K ALL_TAC) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG] THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN BETA_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC SPM_EMB_INJ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                            `iota:B->(A->complex)->complex`; `sg:B->B`;
                            `f:A->complex`; `n:num`] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC]]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n g.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     g IN complex_embeddings l
     ==> RESTRICTION (ring_carrier k) (g o h) IN complex_embeddings k /\
         ?j. j <= SUC n /\
             g = RESTRICTION (ring_carrier l)
                   (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                        (RESTRICTION (ring_carrier k) (g o h)))`,
  let emb_comp = prove
   (`!k l (f:A->B) g.
        ring_homomorphism(k,l) f /\ g IN complex_embeddings l
        ==> RESTRICTION (ring_carrier k) (g o f) IN complex_embeddings k`,
    (* ANT/complex_embeddings.ml *)
    ACCEPT_TAC COMPLEX_EMBEDDINGS_COMPOSE) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B)) IN
    complex_embeddings k`
  ASSUME_TAC THENL [ASM_MESON_TAC[emb_comp]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`;
                 `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))`;
                 `n:num`] SPM_EMB_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `g:B->complex`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
  BETA_TAC THEN MESON_TAC[]);;

let SPM_THETA_RING_ISO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> ring_isomorphism
           (infinite_adele_ring l,
            product_ring (0..SUC n) (\j. infinite_adele_ring k))
           (\z. RESTRICTION (0..SUC n)
                  (\j. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg j x) f)))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `E = \j f. RESTRICTION (ring_carrier l)
                (\x. (iota:B->(A->complex)->complex)
                     (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                                (sg:B->B) j x) f)` THEN
  SUBGOAL_THEN
   `!j f. j <= SUC n /\ f IN complex_embeddings k
          ==> (E:num->(A->complex)->(B->complex)) j f IN
              complex_embeddings l /\
              RESTRICTION (ring_carrier k) (E j f o (h:A->B)) = f`
  (LABEL_TAC "H1") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "E" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`;
                   `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                      (sg:B->B) j`; `f:A->complex`] SPM_EMB_OVER) THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings l
        ==> RESTRICTION (ring_carrier k) (g o (h:A->B)) IN
            complex_embeddings k /\
            ?j. j <= SUC n /\
                g = (E:num->(A->complex)->(B->complex)) j
                      (RESTRICTION (ring_carrier k) (g o h))`
  (LABEL_TAC "H2") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC SPM_EMB_COVER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f i j. f IN complex_embeddings k /\ i <= SUC n /\ j <= SUC n /\
            (E:num->(A->complex)->(B->complex)) i f = E j f
            ==> i = j`
  (LABEL_TAC "H3") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "E" THEN STRIP_TAC THEN
    MATCH_MP_TAC SPM_EMB_INJ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                          `iota:B->(A->complex)->complex`; `sg:B->B`;
                          `f:A->complex`; `n:num`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j f. f IN complex_embeddings k
          ==> (E:num->(A->complex)->(B->complex)) j
                (RESTRICTION (ring_carrier k) (cnj o f)) =
              RESTRICTION (ring_carrier l) (cnj o E j f)`
  (LABEL_TAC "H4") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "E" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`;
                   `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                      (sg:B->B) j`; `f:A->complex`] SPM_EMB_CNJ) THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j f. RESTRICTION (ring_carrier l)
            (\x. (iota:B->(A->complex)->complex)
                 (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                            (sg:B->B) j x) f) =
          (E:num->(A->complex)->(B->complex)) j f`
  (LABEL_TAC "fold") THENL [EXPAND_TAC "E" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_THETA_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_ISOMORPHISM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `y:num->(A->complex)->complex` THEN
    REWRITE_TAC[PRODUCT_RING; INFINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM; IN_UNIV; IN_NUMSEG; LE_0] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Yext") (LABEL_TAC "Yin")) THEN
    ABBREV_TAC
     `x = RESTRICTION (complex_embeddings l)
            (\g:B->complex. (y:num->(A->complex)->complex)
               (@j. j <= SUC n /\
                    g = (E:num->(A->complex)->(B->complex)) j
                          (RESTRICTION (ring_carrier k) (g o (h:A->B))))
               (RESTRICTION (ring_carrier k) (g o h)))` THEN
    SUBGOAL_THEN
     `!j f. j <= SUC n /\ f IN complex_embeddings k
            ==> (x:(B->complex)->complex)
                  ((E:num->(A->complex)->(B->complex)) j f) =
                (y:num->(A->complex)->complex) j f`
    (LABEL_TAC "D1") THENL
     [MAP_EVERY X_GEN_TAC [`j:num`; `f:A->complex`] THEN STRIP_TAC THEN
      USE_THEN "H1" (MP_TAC o SPECL [`j:num`; `f:A->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXPAND_TAC "x" THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      X_GEN_TAC `i:num` THEN BETA_TAC THEN EQ_TAC THENL
       [STRIP_TAC THEN USE_THEN "H3" (fun th -> ASM_SMT_TAC[th]);
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `x:(B->complex)->complex` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
      COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `f:A->complex` THEN
      COND_CASES_TAC THENL
       [USE_THEN "D1" (fun th -> ASM_SIMP_TAC[th]); ASM_SMT_TAC[]];
      X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN EXPAND_TAC "x" THEN
      REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `!j f. j <= SUC n /\ f IN complex_embeddings k
              ==> (x:(B->complex)->complex)
                    (RESTRICTION (ring_carrier l)
                      (cnj o (E:num->(A->complex)->(B->complex)) j f)) =
                  cnj (x (E j f))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        USE_THEN "H4" (fun th -> REWRITE_TAC[GSYM(MP
          (SPECL [`j:num`; `f:A->complex`] th)
          (ASSUME `(f:A->complex) IN complex_embeddings k`))]) THEN
        USE_THEN "D1" (fun th -> SIMP_TAC[th; COMPLEX_EMBEDDINGS_CNJ;
          ASSUME `j <= SUC n`;
          ASSUME `(f:A->complex) IN complex_embeddings k`]) THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
      USE_THEN "H2" (MP_TAC o SPEC `g:B->complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC
       `fg = RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      ASM_SMT_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`x:(B->complex)->complex`; `z:(B->complex)->complex`] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
                IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "X")
      (CONJUNCTS_THEN2 (LABEL_TAC "Z") (LABEL_TAC "eq"))) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
    ASM_CASES_TAC `(g:B->complex) IN complex_embeddings l` THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    USE_THEN "H2" (MP_TAC o SPEC `g:B->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `fg = RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    USE_THEN "eq" (MP_TAC o C AP_THM `fg:A->complex` o C AP_THM `j:num`) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0]]);;

let SPM_THETA_LEFT_INV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n z.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     z IN ring_carrier(infinite_adele_ring l)
     ==> RESTRICTION (complex_embeddings l)
           (\g. RESTRICTION (0..SUC n)
                  (\j. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg j x) f))))
                  (@j. j <= SUC n /\
                       g = RESTRICTION (ring_carrier l)
                             (\x. iota (group_pow (galois_group(k,l) h)
                                          sg j x)
                                  (RESTRICTION (ring_carrier k) (g o h))))
                  (RESTRICTION (ring_carrier k) (g o h))) = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
  GEN_REWRITE_TAC LAND_CONV [RESTRICTION] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[INFINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                                EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[]] THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                 `g:B->complex`] SPM_EMB_COVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `fg = RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SELECT_RULE)) THEN
  ABBREV_TAC
   `i = @j. j <= SUC n /\
            (g:B->complex) =
            RESTRICTION (ring_carrier l)
              (\x. (iota:B->(A->complex)->complex)
                   (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                              (sg:B->B) j x) fg)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0]);;

let SPM_THETA_GL_ISO =
  let SPM_GL_TUPLE_ISO = prove
 (`!(r:A ring) (s:K->B ring) kk (th:A->K->B).
     ring_isomorphism(r,product_ring kk s) th
     ==> group_isomorphism
          (general_linear_group r:(A^N^N)group,
           product_group kk (\j. general_linear_group (s j):(B^N^N)group))
          (\m. RESTRICTION kk (\j. ring_matrix_map (\z. th z j) m))`,
  let hom_in = prove
   (`!r r' (f:C->D) x.
       ring_homomorphism(r,r') f /\ x IN ring_carrier r
       ==> f x IN ring_carrier r'`,
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(K->B)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. j IN kk
        ==> ring_homomorphism(r,(s:K->B ring) j) (\z. (th:A->K->B) z j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\z. (th:A->K->B) z j) = (\x. x j) o th` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `product_ring kk (s:K->B ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group r:(A^N^N)group,
      product_group kk (\j. general_linear_group ((s:K->B ring) j)))
     (\m. RESTRICTION kk
            (\j. ring_matrix_map (\z. (th:A->K->B) z j) m))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!j. j IN kk
          ==> group_homomorphism
               (general_linear_group r:(A^N^N)group,
                general_linear_group ((s:K->B ring) j))
               (ring_matrix_map (\z. (th:A->K->B) z j))`
    MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; PRODUCT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
                RESTRICTION_EXTENSION] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    SIMP_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `M:K->B^N^N` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                                EXTENSIONAL]) THEN
    SUBGOAL_THEN
     `!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
            ==> RESTRICTION kk (\j. ((M:K->B^N^N) j)$a$b) IN
                ring_carrier(product_ring kk (s:K->B ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
          ASM_SMT_TAC[ring_matrix];
      ALL_TAC] THEN
    ABBREV_TAC
     `P:(K->B)^N^N = lambda a b. RESTRICTION kk (\j. ((M:K->B^N^N) j)$a$b)` THEN
    SUBGOAL_THEN `ring_matrix (product_ring kk (s:K->B ring)) (P:(K->B)^N^N)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix] THEN EXPAND_TAC "P" THEN
      ASM_SIMP_TAC[LAMBDA_BETA];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:(K->B)^N^N) IN
      group_carrier(general_linear_group(product_ring kk (s:K->B ring)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      REWRITE_TAC[RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `P:(K->B)^N^N`]
          RING_MATRIX_DET) THEN
        SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
        ALL_TAC] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `(s:K->B ring) i`;
                     `\x:K->B. x i`; `P:(K->B)^N^N`] RING_MATRIX_DET_MAP) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_matrix_map (\x:K->B. x i) (P:(K->B)^N^N) = (M:K->B^N^N) i`
      SUBST1_TAC THENL
       [EXPAND_TAC "P" THEN
        SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
        ASM_REWRITE_TAC[RESTRICTION];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_map (g:(K->B)->A) (P:(K->B)^N^N)` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
      REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
       [ALL_TAC; ASM_SMT_TAC[]] THEN
      EXPAND_TAC "P" THEN
      SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `r:A ring`;
                     `g:(K->B)->A`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)
                         THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  MAP_EVERY X_GEN_TAC [`x:A^N^N`; `y:A^N^N`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq"))) THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(th:A->K->B) ((x:A^N^N)$a$b) = th((y:A^N^N)$a$b)` ASSUME_TAC
      THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `(th:A->K->B) ((x:A^N^N)$a$b) IN ring_carrier(product_ring kk s) /\
    th((y:A^N^N)$a$b) IN ring_carrier(product_ring kk s)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC hom_in THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
  ASM_CASES_TAC `(j:K) IN kk` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  USE_THEN "eq" (MP_TAC o C AP_THM `j:K`) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:B^N^N. m$a$b`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> group_isomorphism
           (general_linear_group (infinite_adele_ring l)
              :(((B->complex)->complex)^N^N)group,
            product_group (0..SUC n)
              (\j. general_linear_group (infinite_adele_ring k)))
           (\m. RESTRICTION (0..SUC n)
                  (\j. ring_matrix_map
                         (\z. RESTRICTION (complex_embeddings k)
                                (\f. z (RESTRICTION (ring_carrier l)
                                         (\x. iota
                                               (group_pow
                                                 (galois_group(k,l) h)
                                                 sg j x) f)))) m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_THETA_RING_ISO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP SPM_GL_TUPLE_ISO) THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
    (REWRITE_RULE[IMP_CONJ] GROUP_ISOMORPHISM_EQ) th)) THEN
  X_GEN_TAC `m:((B->complex)->complex)^N^N` THEN DISCH_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:(B->complex)->complex` THEN ASM_REWRITE_TAC[RESTRICTION]);;

let SPM_THETA_GL_DIAG =
  let SPM_THETA_DIAG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n a.
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     a IN ring_carrier(infinite_adele_ring k)
     ==> RESTRICTION (0..SUC n)
           (\j. RESTRICTION (complex_embeddings k)
                  (\f. RESTRICTION (complex_embeddings l)
                         (\e. a (RESTRICTION (ring_carrier k) (e o h)))
                         (RESTRICTION (ring_carrier l)
                            (\x. iota (group_pow (galois_group(k,l) h)
                                         sg j x) f)))) =
         RESTRICTION (0..SUC n) (\j. a)`,
  let restr_in = prove
   (`!s (f:C->D) x. x IN s ==> RESTRICTION s f x = f x`,
    SIMP_TAC[RESTRICTION]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `f:A->complex` THEN
  ASM_CASES_TAC `(f:A->complex) IN complex_embeddings k` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`;
                   `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                      (sg:B->B) j`; `f:A->complex`] SPM_EMB_OVER) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN STRIP_TAC THEN ASM_SIMP_TAC[restr_in];
    ASM_REWRITE_TAC[RESTRICTION] THEN
    UNDISCH_TAC `(a:(A->complex)->complex) IN ring_carrier(infinite_adele_ring
        k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL] THEN
    ASM_MESON_TAC[]]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (x:((A->complex)->complex)^N^N).
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ring_matrix (infinite_adele_ring k) x
     ==> RESTRICTION (0..SUC n)
           (\j. ring_matrix_map
                  (\z. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg j x) f))))
                  (ring_matrix_map
                     (\a. RESTRICTION (complex_embeddings l)
                            (\e. a (RESTRICTION (ring_carrier k) (e o h))))
                     x)) =
         RESTRICTION (0..SUC n) (\j. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                 `(x:((A->complex)->complex)^N^N)$a$b`] SPM_THETA_DIAG) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[ring_matrix]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `j:num`) THEN ASM_REWRITE_TAC[RESTRICTION]);;

let SPM_THETA_GL_SHIFT =
  let SPM_EMB_SHIFT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg f n j.
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\
     sg IN group_carrier(galois_group(k,l) h) /\ j <= SUC n
     ==> RESTRICTION (ring_carrier l)
           (RESTRICTION (ring_carrier l)
              (\x. iota (group_pow (galois_group(k,l) h) sg j x) f) o sg) =
         RESTRICTION (ring_carrier l)
           (\x. iota (group_pow (galois_group(k,l) h) sg ((j + 1) MOD (n + 2))
                       x) f)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) (h:A->B)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow G (sg:B->B) ((j + 1) MOD (n + 2)) = group_pow G sg (j + 1)`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `j + 1 = n + 2` THENL
     [ASM_REWRITE_TAC[MOD_REFL; ARITH_RULE `~(n + 2 = 0)`] THEN
      CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID; group_pow] THEN
      SUBGOAL_THEN `FINITE(group_carrier G:(B->B)->bool) /\
                    CARD(group_carrier G:(B->B)->bool) = n + 2`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "G" THEN ASM_MESON_TAC[CARD_GALOIS_GROUP_LE;
                                          GALOIS_EXTENSION_EQ_CARD];
        ASM_MESON_TAC[GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER]];
      AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (sg:B->B) (j + 1) = group_pow G sg j o sg`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[GALOIS_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(sg:B->B) x IN ring_carrier l` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(sg:B->B) IN group_carrier G` THEN EXPAND_TAC "G" THEN
  REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM_MESON_TAC[PERMUTES_IN_IMAGE]) in
  let SPM_THETA_SHIFT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (z:(B->complex)->complex).
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h)
     ==> RESTRICTION (0..SUC n)
           (\j. RESTRICTION (complex_embeddings k)
                  (\f. RESTRICTION (complex_embeddings l)
                         (\e. z (RESTRICTION (ring_carrier l) (e o sg)))
                         (RESTRICTION (ring_carrier l)
                            (\x. iota (group_pow (galois_group(k,l) h)
                                         sg j x) f)))) =
         RESTRICTION (0..SUC n)
           (\j. RESTRICTION (complex_embeddings k)
                  (\f. z (RESTRICTION (ring_carrier l)
                            (\x. iota (group_pow (galois_group(k,l) h)
                                         sg ((j + 1) MOD (n + 2)) x) f))))`,
  let restr_in = prove
   (`!s (f:C->D) x. x IN s ==> RESTRICTION s f x = f x`,
    SIMP_TAC[RESTRICTION]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`;
                 `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                    (sg:B->B) j`; `f:A->complex`] SPM_EMB_OVER) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN STRIP_TAC THEN ASM_SIMP_TAC[restr_in] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SPM_EMB_SHIFT THEN ASM_REWRITE_TAC[]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (m:((B->complex)->complex)^N^N).
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h)
     ==> RESTRICTION (0..SUC n)
           (\j. ring_matrix_map
                  (\z. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg j x) f))))
                  (ring_matrix_map
                     (\z. RESTRICTION (complex_embeddings l)
                            (\e. z (RESTRICTION (ring_carrier l) (e o sg))))
                     m)) =
         RESTRICTION (0..SUC n)
           (\j. ring_matrix_map
                  (\z. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg ((j + 1) MOD (n + 2)) x)
                                         f))))
                  m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                 `(m:((B->complex)->complex)^N^N)$a$b`] SPM_THETA_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `j:num`) THEN ASM_REWRITE_TAC[RESTRICTION]);;

let SPM_THETA_GL_HOMEO =
  let SPM_THETA_HOMEO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> homeomorphic_map
           (infinite_adele_topology l,
            product_topology (0..SUC n) (\j. infinite_adele_topology k))
           (\z. RESTRICTION (0..SUC n)
                  (\j. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg j x) f)))))`,
  let tops = prove
   (`!k:C ring.
        topspace(infinite_adele_topology k) =
        ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace (product_topology (0..SUC n)
                (\j. infinite_adele_topology (k:A ring))) =
    ring_carrier (product_ring (0..SUC n) (\j. infinite_adele_ring k))`
  (LABEL_TAC "topP") THENL
   [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF; tops];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_THETA_RING_ISO) THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
    (CONJUNCTS_THEN2 (LABEL_TAC "onto") (LABEL_TAC "inj"))) THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  EXISTS_TAC
   `\y:num->(A->complex)->complex.
      RESTRICTION (complex_embeddings l)
        (\g:B->complex. y
           (@j. j <= SUC n /\
                g = RESTRICTION (ring_carrier l)
                      (\x. (iota:B->(A->complex)->complex)
                           (group_pow (galois_group(k:A ring,l:B ring)
                                         (h:A->B)) (sg:B->B) j x)
                           (RESTRICTION (ring_carrier k) (g o h))))
           (RESTRICTION (ring_carrier k) (g o h)))` THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring l)
        ==> (\y:num->(A->complex)->complex.
              RESTRICTION (complex_embeddings l)
               (\g:B->complex. y
                 (@j. j <= SUC n /\
                      g = RESTRICTION (ring_carrier l)
                            (\x. (iota:B->(A->complex)->complex)
                                 (group_pow (galois_group(k:A ring,l:B ring)
                                               (h:A->B)) (sg:B->B) j x)
                                 (RESTRICTION (ring_carrier k) (g o h))))
                 (RESTRICTION (ring_carrier k) (g o h))))
            ((\z. RESTRICTION (0..SUC n)
                  (\j. RESTRICTION (complex_embeddings k)
                         (\f. z (RESTRICTION (ring_carrier l)
                                  (\x. iota (group_pow (galois_group(k,l) h)
                                               sg j x) f))))) z) = z`
  (LABEL_TAC "linv") THENL
   [REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC SPM_THETA_LEFT_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tops] THEN USE_THEN "topP" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "onto" (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
    [GSYM th]) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  USE_THEN "linv" (fun th -> SIMP_TAC[BETA_RULE th]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\z:(B->complex)->complex.
        RESTRICTION (complex_embeddings k)
         (\f. z (RESTRICTION (ring_carrier l)
                  (\x. (iota:B->(A->complex)->complex)
                       (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                                  (sg:B->B) j x) f)))` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[RESTRICTION]; ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
      [infinite_adele_topology] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\z:(B->complex)->complex.
          z (RESTRICTION (ring_carrier l)
               (\x. (iota:B->(A->complex)->complex)
                    (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                               (sg:B->B) j x) f))` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[RESTRICTION]; ALL_TAC] THEN
      REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(ISPECL
       [`(\g. euclidean):(B->complex)->complex topology`;
        `complex_embeddings (l:B ring)`;
        `RESTRICTION (ring_carrier l)
           (\x. (iota:B->(A->complex)->complex)
                (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                           (sg:B->B) j x) f)`]
       CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `iota:B->(A->complex)->complex`;
                     `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                        (sg:B->B) j`; `f:A->complex`] SPM_EMB_OVER) THEN
      ASM_SIMP_TAC[GROUP_POW];
      REWRITE_TAC[tops; SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:(B->complex)->complex` THEN DISCH_TAC THEN
      USE_THEN "hom" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_RING;
                  IN_CARTESIAN_PRODUCT] THEN
      DISCH_THEN(MP_TAC o SPEC `z:(B->complex)->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
    [infinite_adele_topology] THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "topP" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "onto" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "linv" (fun th -> SIMP_TAC[BETA_RULE th])] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\y:num->(A->complex)->complex. y
      (@j. j <= SUC n /\
           g = RESTRICTION (ring_carrier l)
                 (\x. (iota:B->(A->complex)->complex)
                      (group_pow (galois_group(k:A ring,l:B ring)
                                    (h:A->B)) (sg:B->B) j x)
                      (RESTRICTION (ring_carrier k) (g o h))))
      (RESTRICTION (ring_carrier k) (g o h))` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[RESTRICTION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                 `g:B->complex`] SPM_EMB_COVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `fg = RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SELECT_RULE)) THEN
  ABBREV_TAC
   `i = @j. j <= SUC n /\
            (g:B->complex) =
            RESTRICTION (ring_carrier l)
              (\x. (iota:B->(A->complex)->complex)
                   (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                              (sg:B->B) j x) fg)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `(\y:num->(A->complex)->complex. y i fg) =
    (\w:(A->complex)->complex. w fg) o (\y. y i)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\j:num. infinite_adele_topology (k:A ring)`;
                   `0..SUC n`; `i:num`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
    REWRITE_TAC[infinite_adele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MP_TAC(ISPECL [`(\g. euclidean):(A->complex)->complex topology`;
                   `complex_embeddings (k:A ring)`; `fg:A->complex`]
       CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]]) in
  let SPM_GL_ENTRY_CONTINUOUS = prove
 (`!(r:A ring) (top:A topology) a b.
     topspace top = ring_carrier r /\
     1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
     ==> continuous_map (general_linear_topology r top:(A^N^N)topology,top)
           (\m. m$a$b) /\
         continuous_map (general_linear_topology r top:(A^N^N)topology,top)
           (\m. (ring_matrix_inv r m)$a$b)`,
  (* FLT/gltopology.ml *)
  ACCEPT_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY) in
  let SPM_GL_TUPLE_PACK = prove
 (`!(s:K->B ring) kk (M:K->B^N^N).
     M IN cartesian_product kk (\j. group_carrier(general_linear_group (s j)))
     ==> ((lambda a b. RESTRICTION kk (\j. M j$a$b)):(K->B)^N^N) IN
         group_carrier(general_linear_group(product_ring kk s)) /\
         (!j. j IN kk
              ==> ring_matrix_map (\x:K->B. x j)
                    ((lambda a b. RESTRICTION kk (\j. M j$a$b)):(K->B)^N^N) =
                  M j) /\
         (!j. j IN kk
              ==> ring_matrix_map (\x:K->B. x j)
                    (ring_matrix_inv (product_ring kk s)
                      ((lambda a b. RESTRICTION kk (\j. M j$a$b))
                       :(K->B)^N^N)) =
                  ring_matrix_inv (s j) (M j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                              EXTENSIONAL]) THEN
  ABBREV_TAC
   `P:(K->B)^N^N = lambda a b. RESTRICTION kk (\j. ((M:K->B^N^N) j)$a$b)` THEN
  SUBGOAL_THEN `ring_matrix (product_ring kk (s:K->B ring)) (P:(K->B)^N^N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix] THEN EXPAND_TAC "P" THEN SIMP_TAC[LAMBDA_BETA] THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_matrix];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN kk
        ==> ring_matrix_map (\x:K->B. x i) (P:(K->B)^N^N) = (M:K->B^N^N) i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(K->B)^N^N) IN
    group_carrier(general_linear_group(product_ring kk (s:K->B ring)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REWRITE_TAC[RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `P:(K->B)^N^N`]
        RING_MATRIX_DET) THEN
      SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `(s:K->B ring) i`;
                   `\x:K->B. x i`; `P:(K->B)^N^N`] RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `(s:K->B ring) j`;
                 `\x:K->B. x j`; `P:(K->B)^N^N`] RING_MATRIX_MAP_INV) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION]) in
  let SPM_GL_TUPLE_CONTINUOUS = prove
 (`!(r:A ring) (top:A topology) (s:K->B ring) (tops:K->B topology) kk
    (th:A->K->B).
     ring_homomorphism(r,product_ring kk s) th /\
     continuous_map(top,product_topology kk tops) th /\
     topspace top = ring_carrier r /\
     (!j. j IN kk ==> topspace(tops j) = ring_carrier(s j))
     ==> continuous_map
          (general_linear_topology r top:(A^N^N)topology,
           product_topology kk
             (\j. general_linear_topology (s j) (tops j):(B^N^N)topology))
          (\m. RESTRICTION kk (\j. ring_matrix_map (\z. th z j) m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN kk
        ==> ring_homomorphism(r,(s:K->B ring) j) (\z. (th:A->K->B) z j) /\
            continuous_map(top,(tops:K->B topology) j) (\z. th z j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\z. (th:A->K->B) z j) = (\x. x j) o th` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `product_ring kk (s:K->B ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology kk (tops:K->B topology)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A^N^N` THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(s:K->B ring) j`; `\z. (th:A->K->B) z j`]
      GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `top:A topology`; `a:num`; `b:num`]
    SPM_GL_ENTRY_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    SUBGOAL_THEN
     `(\x:A^N^N. (th:A->K->B) (x$a$b) j) = (\z. th z j) o (\x. x$a$b)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `(\z. (th:A->K->B) z j) o (\x:A^N^N. (ring_matrix_inv r x)$a$b)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN
      X_GEN_TAC `x:A^N^N` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(s:K->B ring) j`; `\z. (th:A->K->B) z j`;
                     `x:A^N^N`] RING_MATRIX_MAP_INV) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[]]]) in
  let SPM_GL_UNPACK_CONTINUOUS = prove
 (`!(r:A ring) (top:A topology) (s:K->B ring) (tops:K->B topology) kk
    (g:(K->B)->A).
     ring_homomorphism(product_ring kk s,r) g /\
     continuous_map(product_topology kk tops,top) g /\
     topspace top = ring_carrier r /\
     (!j. j IN kk ==> topspace(tops j) = ring_carrier(s j))
     ==> continuous_map
          (product_topology kk
             (\j. general_linear_topology (s j) (tops j):(B^N^N)topology),
           general_linear_topology r top:(A^N^N)topology)
          (\M. ring_matrix_map g
                 ((lambda a b. RESTRICTION kk (\j. M j$a$b)):(K->B)^N^N))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              o_DEF] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `M:K->B^N^N` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP SPM_GL_TUPLE_PACK) THEN
    MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `r:A ring`;
                   `g:(K->B)->A`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (product_topology kk
       (\j. general_linear_topology ((s:K->B ring) j)
              ((tops:K->B topology) j):(B^N^N)topology),
      product_topology kk tops)
     (\M:K->B^N^N. RESTRICTION kk (\j. M j$a$b)) /\
    continuous_map
     (product_topology kk
       (\j. general_linear_topology ((s:K->B ring) j)
              ((tops:K->B topology) j):(B^N^N)topology),
      product_topology kk tops)
     (\M:K->B^N^N. RESTRICTION kk (\j. (ring_matrix_inv (s j) (M j))$a$b))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`(s:K->B ring) j`; `(tops:K->B topology) j`;
                   `a:num`; `b:num`] SPM_GL_ENTRY_CONTINUOUS) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THENL
     [SUBGOAL_THEN
       `(\M:K->B^N^N. M j$a$b) = (\m:B^N^N. m$a$b) o (\M. M j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
      SUBGOAL_THEN
       `(\M:K->B^N^N. (ring_matrix_inv ((s:K->B ring) j) (M j))$a$b) =
        (\m:B^N^N. (ring_matrix_inv (s j) m)$a$b) o (\M. M j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology ((s:K->B ring) j)
                  ((tops:K->B topology) j):(B^N^N)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `(g:(K->B)->A) o (\M:K->B^N^N. RESTRICTION kk (\j. M j$a$b))`
        THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT;
         LAMBDA_BETA];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology kk (tops:K->B topology)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `(g:(K->B)->A) o
    (\M:K->B^N^N. RESTRICTION kk
                    (\j. (ring_matrix_inv ((s:K->B ring) j) (M j))$a$b))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology kk (tops:K->B topology)` THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[o_THM; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  X_GEN_TAC `M:K->B^N^N` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SPM_GL_TUPLE_PACK) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inv"))) THEN
  MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`; `r:A ring`; `g:(K->B)->A`;
                 `(lambda a b. RESTRICTION kk (\j. (M:K->B^N^N) j$a$b))
                  :(K->B)^N^N`] RING_MATRIX_MAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
   [REMOVE_THEN "inv" (MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:B^N^N. m$a$b`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
    MP_TAC(ISPECL [`product_ring kk (s:K->B ring)`;
                   `(lambda a b. RESTRICTION kk (\j. (M:K->B^N^N) j$a$b))
                    :(K->B)^N^N`] RING_MATRIX_INV) THEN
    REWRITE_TAC[ring_matrix; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]) in
  let SPM_GL_TUPLE_HOMEO = prove
 (`!(r:A ring) (top:A topology) (s:K->B ring) (tops:K->B topology) kk
    (th:A->K->B) g.
     ring_isomorphisms(r,product_ring kk s) (th,g) /\
     homeomorphic_maps(top,product_topology kk tops) (th,g) /\
     topspace top = ring_carrier r /\
     (!j. j IN kk ==> topspace(tops j) = ring_carrier(s j))
     ==> homeomorphic_maps
          (general_linear_topology r top:(A^N^N)topology,
           product_topology kk
             (\j. general_linear_topology (s j) (tops j):(B^N^N)topology))
          ((\m. RESTRICTION kk (\j. ring_matrix_map (\z. th z j) m)),
           (\M. ring_matrix_map g
                  ((lambda a b. RESTRICTION kk (\j. M j$a$b)):(K->B)^N^N)))`,
  let hom_in = prove
   (`!r r' (f:C->D) x.
       ring_homomorphism(r,r') f /\ x IN ring_carrier r
       ==> f x IN ring_carrier r'`,
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms; homeomorphic_maps] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SPM_GL_TUPLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SPM_GL_UNPACK_CONTINUOUS THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM; ring_matrix] THEN
    X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
    REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
    TRANS_TAC EQ_TRANS `(g:(K->B)->A) ((th:A->K->B) ((m:A^N^N)$a$b))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `i:K` THEN REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    MP_TAC(ISPECL [`r:A ring`; `product_ring kk (s:K->B ring)`;
                   `th:A->K->B`; `(m:A^N^N)$a$b`] hom_in) THEN
    ASM_SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
                 IN_ELIM_THM];
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `M:K->B^N^N` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `(M:K->B^N^N) IN
        cartesian_product kk
          (\x. group_carrier(general_linear_group((s:K->B ring) x)))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]] THEN
    REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
    SUBGOAL_THEN
     `RESTRICTION kk (\j. (M:K->B^N^N) j$a$b) IN
      ring_carrier(product_ring kk (s:K->B ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
      UNDISCH_TAC
       `(M:K->B^N^N) IN
        cartesian_product kk
          (\x. group_carrier(general_linear_group((s:K->B ring) x)))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                  ring_matrix] THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[RESTRICTION]]]) in
  let SPM_RING_HOMEO_MAPS = prove
 (`!(r:A ring) (r':B ring) (top:A topology) (top':B topology) f g.
     ring_isomorphisms(r,r') (f,g) /\ homeomorphic_map(top,top') f /\
     topspace top = ring_carrier r /\ topspace top' = ring_carrier r'
     ==> homeomorphic_maps(top,top') (f,g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_isomorphisms; HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g2:B->A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `g2:B->A` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE; SUBSET; IN_IMAGE];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> homeomorphic_map
           (general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l)
              :(((B->complex)->complex)^N^N)topology,
            product_topology (0..SUC n)
              (\j. general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k)))
           (\m. RESTRICTION (0..SUC n)
                  (\j. ring_matrix_map
                         (\z. RESTRICTION (complex_embeddings k)
                                (\f. z (RESTRICTION (ring_carrier l)
                                         (\x. iota
                                               (group_pow
                                                 (galois_group(k,l) h)
                                                 sg j x) f)))) m))`,
  let tops = prove
   (`!k:C ring.
        topspace(infinite_adele_topology k) =
        ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_THETA_RING_ISO) THEN
  ASM_REWRITE_TAC[ring_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_TAC
      `g:(num->(A->complex)->complex)->(B->complex)->complex`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_THETA_HOMEO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring (l:B ring)`;
                 `product_ring (0..SUC n) (\j:num. infinite_adele_ring (k:A
                     ring))`;
                 `infinite_adele_topology (l:B ring)`;
                 `product_topology (0..SUC n)
                    (\j:num. infinite_adele_topology (k:A ring))`;
                 `(\z:(B->complex)->complex. RESTRICTION (0..SUC n)
       (\j. RESTRICTION (complex_embeddings (k:A ring))
              (\f. z (RESTRICTION (ring_carrier (l:B ring))
                       (\x. (iota:B->(A->complex)->complex)
                             (group_pow (galois_group(k,l) (h:A->B))
                                        (sg:B->B) j x) f)))))`;
                 `(g:(num->(A->complex)->complex)->(B->complex)->complex)`]
                     SPM_RING_HOMEO_MAPS) THEN
  ASM_REWRITE_TAC[tops; TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(\m:((B->complex)->complex)^N^N. RESTRICTION (0..SUC n)
                  (\j. ring_matrix_map
                         (\z. RESTRICTION (complex_embeddings (k:A ring))
                                (\f. z (RESTRICTION (ring_carrier (l:B ring))
                                         (\x. (iota:B->(A->complex)->complex)
                                               (group_pow
                                                 (galois_group(k,l) (h:A->B))
                                                 (sg:B->B) j x) f)))) m)) =
    (\m. RESTRICTION (0..SUC n)
           (\j. ring_matrix_map (\z. (\z:(B->complex)->complex. RESTRICTION
               (0..SUC n)
       (\j. RESTRICTION (complex_embeddings (k:A ring))
              (\f. z (RESTRICTION (ring_carrier (l:B ring))
                       (\x. (iota:B->(A->complex)->complex)
                             (group_pow (galois_group(k,l) (h:A->B))
                                        (sg:B->B) j x) f))))) z j) m))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `m:((B->complex)->complex)^N^N` THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `z:(B->complex)->complex` THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC
   `\M:num->((A->complex)->complex)^N^N.
      ring_matrix_map (g:(num->(A->complex)->complex)->(B->complex)->complex)
       ((lambda a b. RESTRICTION (0..SUC n) (\j. M j$a$b))
        :(num->(A->complex)->complex)^N^N)` THEN
  MATCH_MP_TAC SPM_GL_TUPLE_HOMEO THEN ASM_REWRITE_TAC[tops] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]);;

(* pi_measure n of a Haar measure is a Haar measure on the    *)
(* finite power product_group (0..n) (\j. G). *)
let SPM_PI_MEASURE_HAAR =
  (* local copy of GROUP_ISOMORPHISM_PRODUCT_GROUP_SING
      (FLT/finflat.ml) *)
  let gsing = prove
 (`!(G:K->A group) c.
        group_isomorphism (G c,product_group {c} G)
                          (\y. RESTRICTION {c} (\i. y))`,
  (* Library/grouptheory.ml *)
  ACCEPT_TAC GROUP_ISOMORPHISM_PRODUCT_GROUP_SING) in
  prove
 (`!(G:A group) (top:A topology) (m:A measure_space) n.
     haar_measure G top m /\ second_countable top
     ==> haar_measure (product_group (0..n) (\j:num. G))
                      (product_topology (0..n) (\j:num. top))
                      (pi_measure n m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier (G:A group)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SIMP_TAC[radon_measure; topological_group];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[pi_measure] THEN
    SUBGOAL_THEN `cartesian_product (0..0) (\j:num. measure_carrier (m:A
        measure_space)) =
                  group_carrier (product_group (0..0) (\j:num. (G:A group)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[NUMSEG_SING] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
      EXISTS_TAC `\y:A. RESTRICTION {0} (\i:num. y)` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`(\j:num. G):num->A group`; `0`]
          gsing) THEN REWRITE_TAC[];
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN MESON_TAC[]];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `\x:num->A. x 0` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_COMPONENTWISE;
                  TOPSPACE_PRODUCT_TOPOLOGY; IN_SING] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_EXTENSIONAL; IN_SING] THEN
        MESON_TAC[];
        SIMP_TAC[COND_CLAUSES; CONTINUOUS_MAP_ID; ETA_AX];
        MP_TAC(ISPECL [`(\j:num. top):num->A topology`; `{0}`; `0`]
          CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN REWRITE_TAC[IN_SING];
        REWRITE_TAC[cartesian_product; IN_ELIM_THM; extensional_arb_lemma;
            IN_SING;
                    FUN_EQ_THM] THEN MESON_TAC[]]];
    REWRITE_TAC[pi_measure] THEN
    SUBGOAL_THEN `cartesian_product (0..SUC n) (\j:num. measure_carrier (m:A
        measure_space)) =
                  group_carrier (product_group (0..SUC n) (\j:num. (G:A
                      group)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`prod_group (product_group (0..n) (\j:num. G)) (G:A group)`;
      `prod_topology (product_topology (0..n) (\j:num. top)) (top:A topology)`]
          THEN
    MP_TAC(ISPECL [`(\j:num. G):num->A group`; `(\j:num. top):num->A topology`;
                   `SUC n`; `0..n`] product_group_insert_lemma) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM(REWRITE_RULE[LE_0] (SPEC `0` (CONJUNCT2 NUMSEG_CLAUSES)))]
        THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM)
     (ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP)) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
      MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
      EXISTS_TAC `(\p:A#(num->A). RESTRICTION (0..SUC n)
                     (\i. if i = SUC n then FST p else SND p i)) o
                  (\(x:num->A,y:A). y,x)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
        EXISTS_TAC `prod_group (G:A group) (product_group (0..n) (\j:num. G))`
            THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`product_group (0..n) (\j:num. (G:A group))`; `G:A
            group`]
          GROUP_ISOMORPHISMS_PROD_GROUP_SWAP) THEN
        SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM];
        REWRITE_TAC[CONJUNCT1 PROD_GROUP; CONJUNCT1 PRODUCT_GROUP;
                    FORALL_PAIR_THM; IN_CROSS; o_THM; cartesian_product;
                    IN_ELIM_THM; extensional_arb_lemma; FUN_EQ_THM;
                        RESTRICTION] THEN
        CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[IN_NUMSEG; LE_0]
            THEN
        MAP_EVERY X_GEN_TAC [`t:num->A`; `y:A`] THEN STRIP_TAC THEN
        X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j = SUC n` THEN
        ASM_REWRITE_TAC[LE_REFL] THEN ASM_CASES_TAC `j <= SUC n` THEN
        ASM_REWRITE_TAC[] THEN
        (FIRST_X_ASSUM MATCH_MP_TAC ORELSE
         (CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC)) THEN
        ASM_ARITH_TAC];
      MATCH_MP_TAC HOMEOMORPHIC_MAP_EQ THEN
      EXISTS_TAC `(\p:A#(num->A). RESTRICTION (0..SUC n)
                     (\i. if i = SUC n then FST p else SND p i)) o
                  (\(x:num->A,y:A). y,x)` THEN CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                    FORALL_PAIR_THM; IN_CROSS; o_THM; cartesian_product;
                    IN_ELIM_THM; extensional_arb_lemma; FUN_EQ_THM;
                        RESTRICTION] THEN
        CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[IN_NUMSEG; LE_0]
            THEN
        MAP_EVERY X_GEN_TAC [`t:num->A`; `y:A`] THEN STRIP_TAC THEN
        X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j = SUC n` THEN
        ASM_REWRITE_TAC[LE_REFL] THEN ASM_CASES_TAC `j <= SUC n` THEN
        ASM_REWRITE_TAC[] THEN
        (FIRST_X_ASSUM MATCH_MP_TAC ORELSE
         (CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC)) THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC HOMEOMORPHIC_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology)
                      (product_topology (0..n) (\j:num. top))` THEN
        ASM_REWRITE_TAC[HOMEOMORPHIC_MAP_SWAP]]]]);;

(* the Haar scalar of the Theta model: the pushforward of a *)
(* Haar measure of GL(A_inf l) along the Theta GL map is a positive multiple *)
(* of pi_measure (SUC n) of a Haar measure of GL(A_inf k).                   *)
let SPM_THETA_HAAR_SCALAR =
  let tops = prove
   (`!k:C ring.
        topspace(infinite_adele_topology k) =
        ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (ml:(((B->complex)->complex)^N^N)measure_space)
    (mk:(((A->complex)->complex)^N^N)measure_space).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     haar_measure (general_linear_group (infinite_adele_ring l))
       (general_linear_topology (infinite_adele_ring l)
          (infinite_adele_topology l)) ml /\
     haar_measure (general_linear_group (infinite_adele_ring k))
       (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k)) mk
     ==> ?c. &0 < c /\
             measure_carrier
              (pushforward_measure
            (\m. RESTRICTION (0..SUC n)
                    (\j. ring_matrix_map
                           (\z. RESTRICTION (complex_embeddings k)
                                  (\f. z (RESTRICTION (ring_carrier l)
                                           (\x. iota
                                                 (group_pow
                                                   (galois_group(k,l) h)
                                                   sg j x) f)))) m))
            (group_carrier (product_group (0..SUC n) (\j. general_linear_group
                (infinite_adele_ring k))))
            ml) =
             measure_carrier (pi_measure (SUC n) mk) /\
             !s. s IN measure_sets (pi_measure (SUC n) mk) /\
                 s IN measure_sets
                  (pushforward_measure
            (\m. RESTRICTION (0..SUC n)
                    (\j. ring_matrix_map
                           (\z. RESTRICTION (complex_embeddings k)
                                  (\f. z (RESTRICTION (ring_carrier l)
                                           (\x. iota
                                                 (group_pow
                                                   (galois_group(k,l) h)
                                                   sg j x) f)))) m))
            (group_carrier (product_group (0..SUC n) (\j. general_linear_group
                (infinite_adele_ring k))))
            ml)
                 ==> (s IN measure_finite
                       (pushforward_measure
            (\m. RESTRICTION (0..SUC n)
                    (\j. ring_matrix_map
                           (\z. RESTRICTION (complex_embeddings k)
                                  (\f. z (RESTRICTION (ring_carrier l)
                                           (\x. iota
                                                 (group_pow
                                                   (galois_group(k,l) h)
                                                   sg j x) f)))) m))
            (group_carrier (product_group (0..SUC n) (\j. general_linear_group
                (infinite_adele_ring k))))
            ml) <=>
                      s IN measure_finite (pi_measure (SUC n) mk)) /\
                     measure_value
                      (pushforward_measure
            (\m. RESTRICTION (0..SUC n)
                    (\j. ring_matrix_map
                           (\z. RESTRICTION (complex_embeddings k)
                                  (\f. z (RESTRICTION (ring_carrier l)
                                           (\x. iota
                                                 (group_pow
                                                   (galois_group(k,l) h)
                                                   sg j x) f)))) m))
            (group_carrier (product_group (0..SUC n) (\j. general_linear_group
                (infinite_adele_ring k))))
            ml) s =
                     c * measure_value (pi_measure (SUC n) mk) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `second_countable
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[tops; SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE THEN
  MAP_EVERY EXISTS_TAC
   [`product_group (0..SUC n)
      (\j. general_linear_group (infinite_adele_ring (k:A ring))
            :(((A->complex)->complex)^N^N)group)`;
    `product_topology (0..SUC n)
       (\j. general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k)
             :(((A->complex)->complex)^N^N)topology)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SPM_PI_MEASURE_HAAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_group (infinite_adele_ring (l:B ring))
         :(((B->complex)->complex)^N^N)group`;
      `general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology l):(((B->complex)->complex)^N^N)topology`]
             THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SPM_THETA_GL_ISO; MATCH_MP_TAC SPM_THETA_GL_HOMEO] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG]]);;

(* arch_haar_gl2 k is a Haar measure (number field k).      *)
let SPM_ARCH_HAAR_GL2 = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(infinite_adele_ring k))
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k))
           (arch_haar_gl2 k)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[arch_haar_gl2] THEN
  CONV_TAC SELECT_CONV THEN
  ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD]);;

(* a product-measurable set with a.e. null sections is    *)
(* null (sigma-finite product; cf. PROD_NULL_SECTIONS for the converse).  *)
let SPM_PROD_NULL_OF_SECTIONS = prove
 (`!(m1:A measure_space) (m2:B measure_space) (e:A#B->bool).
     sigma_finite_measure (prod_measure m1 m2) /\
     e IN measure_sets (prod_measure m1 m2) /\
     measure_ae m1 (\x. measure_null m2 {y | (x,y) IN e})
     ==> measure_null (prod_measure m1 m2) e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:(A#B->bool)->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN measure_finite
             (prod_measure (m1:A measure_space) (m2:B measure_space))
        ==> measure_null (prod_measure m1 m2) ((e:A#B->bool) INTER a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A#B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((e:A#B->bool) INTER a) IN
      measure_finite (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `a:A#B->bool` THEN
      ASM_SIMP_TAC[MEASURE_SETS_INTER; MEASURE_FINITE_IMP_SETS; INTER_SUBSET];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TONELLI_SETS) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[measure_null] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `\x:A. (&0:real)`;
      `\x:A. measure_value (m2:B measure_space)
               {y:B | (x,y) IN (e:A#B->bool) INTER a}`]
      MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. measure_null (m2:B measure_space)
                        {y:B | (x,y) IN (e:A#B->bool)}` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`;
                   `{y:B | (x:A,y) IN (e:A#B->bool) INTER a}`;
                   `{y:B | (x:A,y) IN (e:A#B->bool)}`] MEASURE_NULL_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[measure_null] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `({}:A#B->bool) INSERT c` COUNTABLE_AS_IMAGE) THEN
  ASM_REWRITE_TAC[COUNTABLE_INSERT; NOT_INSERT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:num->A#B->bool`) THEN
  MP_TAC(ISPEC `prod_measure (m1:A measure_space) (m2:B measure_space)`
    MEASURE_NULL_EMPTY) THEN
  REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(e:A#B->bool) = UNIONS {e INTER (f:num->A#B->bool) n | n IN (:num)}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `e:A#B->bool`] MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM measure_null] THEN
  MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `n:num` THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* left translates of null sets are null.                 *)
let SPM_HAAR_TRANSLATE_NULL = prove
 (`!(G:A group) (mu:A measure_space) (a:A) (n:A->bool).
     left_invariant_measure G mu /\ a IN group_carrier G /\ measure_null mu n
     ==> measure_null mu {y | y IN group_carrier G /\ group_mul G a y IN n}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
                 `mu:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MP_TAC o AP_TERM `(IN) (n:A->bool)`)
                     (MP_TAC o C AP_THM `n:A->bool`))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  UNDISCH_TAC `measure_null (mu:A measure_space) n` THEN
  REWRITE_TAC[measure_null] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
  ASM_REWRITE_TAC[]);;

(* the local group facts of arch_haar_gl2 k on GL_2 of    *)
(* the infinite adeles (the measure hypotheses of the fibre theorem).    *)
let SPM_LOCAL_GROUP_FACTS =
  let SPM_HAAR_SHEAR_NULL = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (sh:A#A->A) (a:A->A)
    (b:A->bool).
     haar_measure G top mu /\ second_countable top /\
     continuous_map (prod_topology top top,top) sh /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> a x IN group_carrier G /\ sh(x,y) = group_mul G (a x) y) /\
     borel_in top b /\ measure_null mu b
     ==> measure_null (prod_measure mu mu)
           {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN b}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!u:A->bool. open_in top u ==> u IN measure_sets mu`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
    ASM_SIMP_TAC[borel_in_RULES];
    ALL_TAC] THEN
  MATCH_MP_TAC SPM_PROD_NULL_OF_SECTIONS THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`prod_topology (top:A topology) top`; `top:A topology`;
                   `sh:A#A->A`; `b:A->bool`]
      BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `(a:A->A) x`;
                   `b:A->bool`] SPM_HAAR_TRANSLATE_NULL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `group_id G:A`] o
        check (fun th -> can (find_term ((=) `sh:A#A->A`)) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `s = t ==> measure_null (m:B measure_space) s ==> measure_null m t`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CROSS] THEN X_GEN_TAC `y:A` THEN
    ASM_CASES_TAC `(y:A) IN group_carrier G` THEN ASM_SIMP_TAC[]]) in
  let SPM_HAAR_SHEAR_SETS = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (sh:A#A->A) (a:A->A)
    (s:A->bool).
     haar_measure G top mu /\ second_countable top /\
     continuous_map (prod_topology top top,top) sh /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> a x IN group_carrier G /\ sh(x,y) = group_mul G (a x) y) /\
     s IN measure_sets mu
     ==> {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN s} IN
         measure_sets (prod_measure mu mu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `radon_measure top (mu:A measure_space)`) THEN
  MP_TAC(ASSUME `topological_group (G:A group) top`) THEN
  REWRITE_TAC[radon_measure; topological_group] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u:A->bool. open_in top u ==> u IN measure_sets mu`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && not(can (find_term is_exists) (concl th)) &&
      can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
    ASM_SIMP_TAC[borel_in_RULES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th) &&
    can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`top:A topology`; `mu:A measure_space`;
                 `((s:A->bool) DIFF t) UNION (t DIFF s)`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{z | z IN group_carrier G CROSS group_carrier G /\ (sh:A#A->A) z IN t} IN
    measure_sets (prod_measure mu mu)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`prod_topology (top:A topology) top`; `top:A topology`;
                   `sh:A#A->A`; `t:A->bool`]
      BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                 `sh:A#A->A`; `a:A->A`; `d:A->bool`] SPM_HAAR_SHEAR_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN group_carrier G CROSS group_carrier G /\ (sh:A#A->A) z IN s} =
    ({z | z IN group_carrier G CROSS group_carrier G /\ sh z IN t} DIFF
     {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN d}) UNION
    ({z | z IN group_carrier G CROSS group_carrier G /\ sh z IN s} INTER
     {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN d})`
  SUBST1_TAC THENL
   [MP_TAC(ASSUME `((s:A->bool) DIFF t) UNION (t DIFF s) SUBSET d`) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS];
    MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `{z | z IN group_carrier G CROSS group_carrier G /\
           (sh:A#A->A) z IN d}` THEN
    ASM_REWRITE_TAC[INTER_SUBSET]]) in
  let SPM_PUSHFORWARD_SELF_NULL = prove
 (`!(f:A->A) (u:A->bool) (m:A measure_space) (n:A->bool).
     (!x. x IN measure_carrier m ==> f x IN u) /\
     pushforward_measure f u m = m /\ measure_null m n
     ==> measure_null m {x | x IN measure_carrier m /\ f x IN n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->A`; `u:A->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MP_TAC o AP_TERM `(IN) (n:A->bool)`)
                     (MP_TAC o C AP_THM `n:A->bool`)))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  UNDISCH_TAC `measure_null (m:A measure_space) n` THEN
  REWRITE_TAC[measure_null] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
  ASM_REWRITE_TAC[]) in
  let SPM_HAAR_INV_NULL = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (n:A->bool).
     haar_measure G top mu /\ second_countable top /\ measure_null mu n
     ==> measure_null mu {x | x IN group_carrier G /\ group_inv G x IN n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `mu:A measure_space`; `n:A->bool`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                 `\z:A#A. group_mul G (group_inv G (FST z)) (SND z)`;
                 `group_inv G:A->A`; `b:A->bool`] SPM_HAAR_SHEAR_NULL) THEN
  ASM_SIMP_TAC[GROUP_INV; FST; SND] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\z:A#A. SND z,FST z`;
    `measure_carrier (mu:A measure_space) CROSS measure_carrier mu`;
    `prod_measure (mu:A measure_space) mu`;
    `{z | z IN group_carrier G CROSS group_carrier G /\
          group_mul G (group_inv G (FST z)) (SND z) IN (b:A->bool)}`]
    SPM_PUSHFORWARD_SELF_NULL) THEN
  REWRITE_TAC[PROD_MEASURE_SWAP; PROD_MEASURE_CARRIER] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PROD_NULL_SECTIONS) THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?y:A. y IN group_carrier G /\ ~(y IN N)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `~(s SUBSET t) ==> ?y:A. y IN s /\ ~(y IN t)`) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~measure_null (mu:A measure_space) (group_carrier G)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `N:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP SPM_HAAR_TRANSLATE_NULL
    (CONJ (ASSUME `left_invariant_measure (G:A group) mu`)
          (CONJ (ASSUME `(y:A) IN group_carrier G`) th)))) THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
    (REWRITE_RULE[IMP_CONJ] MEASURE_NULL_SUBSET) th)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CROSS; FST; SND] THEN
  X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
               GROUP_MUL_LINV; GROUP_MUL_RID] THEN
  UNDISCH_TAC `(n:A->bool) SUBSET b` THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let SPM_HAAR_INV_SETS = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (s:A->bool).
     haar_measure G top mu /\ second_countable top /\ s IN measure_sets mu
     ==> {x | x IN group_carrier G /\ group_inv G x IN s} IN measure_sets mu`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `radon_measure top (mu:A measure_space)`) THEN
  MP_TAC(ASSUME `topological_group (G:A group) top`) THEN
  REWRITE_TAC[radon_measure; topological_group] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th) &&
    can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                 `((s:A->bool) DIFF t) UNION (t DIFF s)`]
    SPM_HAAR_INV_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_inv G x IN (t:A->bool)} IN
    measure_sets mu`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && not(can (find_term is_exists) (concl th)) &&
      can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
    MP_TAC(ISPECL [`top:A topology`; `top:A topology`;
                   `group_inv G:A->A`; `t:A->bool`]
      BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_inv G x IN (s:A->bool)} =
    ({x | x IN group_carrier G /\ group_inv G x IN t} DIFF
     {x | x IN group_carrier G /\ group_inv G x IN (s DIFF t) UNION (t DIFF s)})
    UNION
    ({x | x IN group_carrier G /\ group_inv G x IN s} INTER
     {x | x IN group_carrier G /\
          group_inv G x IN (s DIFF t) UNION (t DIFF s)})`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS];
    MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `{x | x IN group_carrier G /\
           group_inv G x IN ((s:A->bool) DIFF t) UNION (t DIFF s)}` THEN
    ASM_REWRITE_TAC[INTER_SUBSET]]) in

  let tops = prove
   (`!k:C ring.
        topspace(infinite_adele_topology k) =
        ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  prove
 (`!k:A ring.
     number_field k
     ==> left_invariant_measure (general_linear_group(infinite_adele_ring k))
           (arch_haar_gl2 k) /\
         sigma_finite_measure (arch_haar_gl2 k) /\
         (!s. s IN measure_sets (arch_haar_gl2 k)
              ==> {z | z IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                            CROSS group_carrier
                              (general_linear_group(infinite_adele_ring k)) /\
                       group_mul (general_linear_group(infinite_adele_ring k))
                        (FST z) (SND z) IN s} IN
                  measure_sets
                   (prod_measure (arch_haar_gl2 k) (arch_haar_gl2 k))) /\
         (!s. s IN measure_sets (arch_haar_gl2 k)
              ==> {z | z IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                            CROSS group_carrier
                              (general_linear_group(infinite_adele_ring k)) /\
                       group_mul (general_linear_group(infinite_adele_ring k))
                        (group_inv
                          (general_linear_group(infinite_adele_ring k))
                          (FST z)) (SND z) IN s} IN
                  measure_sets
                   (prod_measure (arch_haar_gl2 k) (arch_haar_gl2 k))) /\
         (!s. s IN measure_sets (arch_haar_gl2 k)
              ==> {x | x IN group_carrier
                              (general_linear_group(infinite_adele_ring k)) /\
                       group_inv (general_linear_group(infinite_adele_ring k))
                        x IN s} IN
                  measure_sets (arch_haar_gl2 k))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SPM_ARCH_HAAR_GL2) THEN
  SUBGOAL_THEN
   `second_countable
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[tops; SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(infinite_adele_ring (k:A ring)))
     (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`
  ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[haar_measure];
    ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SPM_HAAR_SHEAR_SETS THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
      `\x:((A->complex)->complex)^2^2. x`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o REWRITE_RULE[topological_group] o check (fun th ->
        let c = fst(strip_comb(concl th)) in
        is_const c && fst(dest_const c) = "topological_group")) THEN
      SIMP_TAC[];
      SIMP_TAC[]];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SPM_HAAR_SHEAR_SETS THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
      `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
        :((A->complex)->complex)^2^2->((A->complex)->complex)^2^2`] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SPM_HAAR_INV_SETS THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology` THEN
    ASM_REWRITE_TAC[]]);;
