(* ========================================================================= *)
(* The Jacobson radical of an algebra of operators acts topologically        *)
(* nilpotently on a finitely generated module; elements of a maximal ideal   *)
(* of an idempotent splitting on the corner of its idempotent.               *)
(*                                                                           *)
(* Let r be a ring, mo a maximal ideal of r, G a finitely generated          *)
(* r-module and b a ring that acts on G compatibly with r through a ring     *)
(* homomorphism hb : r -> b (sb (hb a) y = so a y). Nothing else is asked of *)
(* b: it need not be finite over r and need not act faithfully; r need not   *)
(* be local, noetherian or complete.                                         *)
(*                                                                           *)
(*   MLTN_JACOBSON_TOPOLOGICALLY_NILPOTENT: for x in the Jacobson radical of *)
(*     b and every k some power of x maps G into mo^k G.                     *)
(*   MLTN_IDEMPOTENT_CORNER_TOPOLOGICALLY_NILPOTENT: for a maximal ideal mm  *)
(*     of b, an idempotent ex of b that lies in every other maximal ideal,   *)
(*     and t in mm: for every k some power of t maps the corner of ex        *)
(*     (ihara_corner_submodule) into mo^k G.                                 *)
(*   MLTN_SPLITTING_CORNER_TOPOLOGICALLY_NILPOTENT: the same for an          *)
(*     idempotent splitting (e,mb) of b, i < n and t in mb i. It is          *)
(*     IHARA_EXISTS_POW_SMUL_CORNER_IN_MODULE_IDEAL_POW                      *)
(*     (FLT/iharacornerpow.ml) with "the module is finitely generated        *)
(*     over r" in the place of "b is a finite algebra over r".               *)
(*   MLRR_CORNER_TOPNILPOTENT: the form for a ring of operators that acts by *)
(*     evaluation (module b (G,I)), at one vector: t in mb i ==> for every k *)
(*     some power of t maps e i v into mo^k G. It is the converse of         *)
(*     MLRC_SPLITTING_NILPOTENT_IN_MAXIMAL (FLT/ml_p_refine_coh.ml),         *)
(*     and is stated with the hypotheses of that lemma (of which local_ring, *)
(*     noetherian_ring and t IN ring_carrier b are not used here).           *)
(*                                                                           *)
(* How the proofs go. The action of x is r-linear, so by the Cayley-Hamilton *)
(* theorem for a module with m generators (MODULE_CAYLEY_HAMILTON) there are *)
(* c 0, ..., c m in r with c m = 1 and sum_i c i x^i y = 0 for all y in G.   *)
(* Let j be the least index with c j outside mo. In the sum the terms below  *)
(* j lie in mo G and the terms above j in x^(j+1) G, so c j x^j y lies in W  *)
(* = mo G + x^(j+1) G; W is a b-submodule and c j is invertible modulo mo,   *)
(* so x^j y lies in W. Hence G = Z + x G for the b-submodule Z of the y with *)
(* x^j y in mo G, and Z = G by Nakayama's lemma for the Jacobson radical     *)
(* (MODULE_NAKAYAMA_JACOBSON; G is finitely generated over b as it is over   *)
(* r): x^j G lies in mo G. As x^j is r-linear, x^(j k) G lies in mo^k G by   *)
(* induction on k. For a maximal ideal mm with its idempotent ex and t in mm *)
(* the product t ex lies in every maximal ideal of b, and (t ex)^d ex = t^d  *)
(* ex (IHARA_POW_MUL_IDEMPOTENT).                                            *)
(*                                                                           *)
(* The needs lines, each with what the file cites from it:                   *)
(* FLT/iharacornerpow.ml (IHARA_POW_MUL_IDEMPOTENT; through it               *)
(* FLT/iharacorner.ml with ihara_idempotent_splitting,                       *)
(* ihara_corner_submodule, IHARA_TOWER_SMUL_COMMUTE and                      *)
(* IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL, and Algebra/completion.ml with  *)
(* module_ideal_pow), FLT/iharacornermap.ml                                  *)
(* (IHARA_TOWER_SMUL_IN_MODULE_IDEAL_POW), Library/linear_algebra.ml         *)
(* (MODULE_CAYLEY_HAMILTON), Algebra/primes.ml (MODULE_NAKAYAMA_JACOBSON,    *)
(* MAXIMAL_IDEAL_INVERSE_MOD).                                               *)
(* ========================================================================= *)

let ml_p_topnil_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/iharacornerpow.ml";;
type_invention_error := false;;
needs "FLT/iharacornermap.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;

let ml_p_topnil_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In an abelian group, if a finite sum is zero and all its terms but one    *)
(* lie in a subgroup, then so does that one.                                 *)
(* ------------------------------------------------------------------------- *)

let MLTN_GROUP_SUM_TERM_IN_SUBGROUP = prove
 (`!(G:A group) h (s:K->bool) f a.
        abelian_group G /\ h subgroup_of G /\ FINITE s /\ a IN s /\
        f a IN group_carrier G /\
        (!i. i IN s /\ ~(i = a) /\ f i IN group_carrier G ==> f i IN h) /\
        group_sum G s f = group_id G
        ==> f a IN h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `a:K`; `(s:K->bool) DELETE a`; `f:K->A`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `s:K->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INSERT_DELETE; IN_DELETE] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `(f:K->A) a`;
                 `group_sum G ((s:K->bool) DELETE a) (f:K->A)`]
    IN_SUBGROUP_MUL_CANCEL) THEN
  ASM_REWRITE_TAC[GROUP_SUM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[IN_DELETE] THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[IN_SUBGROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* A tower of scalars: a ring b acts on an r-module G compatibly with r      *)
(* through hb : r -> b (sb (hb a) y = so a y). Then the action of an element *)
(* of b is r-linear, a b-submodule is an r-submodule, G is finitely          *)
(* generated over b if it is so over r, and j^k G is a b-submodule for every *)
(* ideal j of r.                                                             *)
(* ------------------------------------------------------------------------- *)

let MLTN_TOWER_SMUL_HOMOMORPHISM = prove
 (`!(r:A ring) (b:B ring) hb (G:M group) so sb f.
        ring_homomorphism (r,b) hb /\ module r (G,so) /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        f IN ring_carrier b
        ==> module_homomorphism r ((G,so),(G,so)) (sb f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_homomorphism] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `y:M`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC IHARA_TOWER_SMUL_COMMUTE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `b:B ring`; `hb:A->B`; `G:M group`] THEN
    ASM_REWRITE_TAC[]]);;

let MLTN_TOWER_SUBMODULE = prove
 (`!(r:A ring) (b:B ring) hb (G:M group) so sb t.
        ring_homomorphism (r,b) hb /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        submodule b (G,sb) t
        ==> submodule r (G,so) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `z:M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:M) IN group_carrier G /\ (hb:A->B) a IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(so:A->M->M) a z = sb ((hb:A->B) a) z` SUBST1_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MLTN_TOWER_FINITELY_GENERATED = prove
 (`!(r:A ring) (b:B ring) hb (G:M group) so sb.
        ring_homomorphism (r,b) hb /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        finitely_generated_module r (G,so)
        ==> finitely_generated_module b (G,sb)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:M->bool` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `s:M->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
  MATCH_MP_TAC MLTN_TOWER_SUBMODULE THEN
  MAP_EVERY EXISTS_TAC [`b:B ring`; `hb:A->B`; `sb:B->M->M`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
  ASM_REWRITE_TAC[]);;

let MLTN_TOWER_SUBMODULE_IDEAL_POW = prove
 (`!(r:A ring) (b:B ring) hb (G:M group) so sb j k.
        ring_homomorphism (r,b) hb /\ module r (G,so) /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        ring_ideal r j
        ==> submodule b (G,sb) (module_ideal_pow r (G,so) j k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `G:M group`; `so:A->M->M`]
      SUBMODULE_IMP_SUBGROUP) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_POW THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B`; `y:M`] THEN STRIP_TAC THEN
    MATCH_MP_TAC IHARA_TOWER_SMUL_IN_MODULE_IDEAL_POW THEN
    MAP_EVERY EXISTS_TAC [`b:B ring`; `hb:A->B`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Cayley-Hamilton theorem in a tower: an element f of b satisfies on G  *)
(* a monic polynomial with coefficients in r (MODULE_CAYLEY_HAMILTON for the *)
(* r-linear map sb f, with the iterates written as powers of f).             *)
(* ------------------------------------------------------------------------- *)

let MLTN_TOWER_CAYLEY_HAMILTON = prove
 (`!(r:A ring) (b:B ring) hb (G:M group) so sb f.
        ring_homomorphism (r,b) hb /\ module r (G,so) /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        finitely_generated_module r (G,so) /\ f IN ring_carrier b
        ==> ?m c. c m = ring_1 r /\ (!i. c i IN ring_carrier r) /\
                  !y. y IN group_carrier G
                      ==> group_sum G (0..m)
                           (\i. so (c i) (sb (ring_pow b f i) y)) =
                          group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:M->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finitely_generated_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:M group`; `so:A->M->M`;
                 `(sb:B->M->M) f`; `s:M->bool`] MODULE_CAYLEY_HAMILTON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLTN_TOWER_SMUL_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`b:B ring`; `hb:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`CARD(s:M->bool)`; `c:num->A`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`b:B ring`; `G:M group`; `sb:B->M->M`; `f:B`; `y:M`]
    MODULE_ITER_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The case k = 1. Let mo be a maximal ideal of r, G a finitely generated    *)
(* r-module on which b acts compatibly with r, and x in the Jacobson radical *)
(* of b. Then some power of x maps G into mo G.                              *)
(* ------------------------------------------------------------------------- *)

let MLTN_JACOBSON_POW_IN_IDEAL_MODULE = prove
 (`!(r:A ring) mo (b:B ring) hb (G:M group) so sb x.
        maximal_ideal r mo /\ ring_homomorphism (r,b) hb /\
        module r (G,so) /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        finitely_generated_module r (G,so) /\
        x IN jacobson_radical b
        ==> ?d. !y. y IN group_carrier G
                    ==> sb (ring_pow b x d) y IN
                        module_ideal_pow r (G,so) mo 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier b` ASSUME_TAC THENL
   [ASM_MESON_TAC[JACOBSON_RADICAL_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (mo:A->bool) /\ ~(ring_1 r IN mo)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (G:M group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  LABEL_TAC "soc" (MATCH_MP MODULE_SMUL
    (ASSUME `module (r:A ring) (G:M group,so)`)) THEN
  LABEL_TAC "sbc" (MATCH_MP MODULE_SMUL
    (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
  (* The polynomial of x, its least coefficient c j outside mo, and an      *)
  (* inverse cinv of c j modulo mo.                                         *)
  MP_TAC(ISPECL [`r:A ring`; `b:B ring`; `hb:A->B`; `G:M group`;
                 `so:A->M->M`; `sb:B->M->M`; `x:B`]
    MLTN_TOWER_CAYLEY_HAMILTON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ch"))))) THEN
  SUBGOAL_THEN `?j. ~((c:num->A) j IN mo)` MP_TAC THENL
   [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "low" o REWRITE_RULE[]))) THEN
  SUBGOAL_THEN `j:num <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    USE_THEN "low" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `(c:num->A) j`]
    MAXIMAL_IDEAL_INVERSE_MOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cinv:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub r (ring_1 r) (ring_mul r cinv ((c:num->A) j)) IN mo`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`;
                   `ring_mul r cinv ((c:num->A) j)`; `ring_1 r:A`]
      IN_RING_IDEAL_SUB_SYM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1];
    ALL_TAC] THEN
  (* nq = mo G, a b-submodule.                                              *)
  ABBREV_TAC `nq = module_ideal_pow r (G:M group,so:A->M->M) mo 1` THEN
  SUBGOAL_THEN `submodule b (G:M group,sb:B->M->M) nq` ASSUME_TAC THENL
   [EXPAND_TAC "nq" THEN MATCH_MP_TAC MLTN_TOWER_SUBMODULE_IDEAL_POW THEN
    EXISTS_TAC `hb:A->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a z. a IN mo /\ z IN group_carrier G ==> (so:A->M->M) a z IN nq`
  (LABEL_TAC "nqinc") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "nq" THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:M group,so:A->M->M)`; `mo:A->bool`;
                   `1`; `a:A`; `z:M`] MODULE_IDEAL_POW_INC) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow b (x:B) j IN ring_carrier b /\
    ring_pow b x (SUC j) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  (* wq = mo G + x^(j+1) G, a b-submodule that contains nq and x^(j+1) G    *)
  (* and is closed under the scalars of r.                                  *)
  ABBREV_TAC
   `wq = group_setmul G nq
          (IMAGE ((sb:B->M->M) (ring_pow b x (SUC j))) (group_carrier G))` THEN
  SUBGOAL_THEN `submodule b (G:M group,sb:B->M->M) wq` ASSUME_TAC THENL
   [EXPAND_TAC "wq" THEN MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(wq:M->bool) subgroup_of G /\ (nq:M->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL [`b:B ring`; `G:M group`; `sb:B->M->M`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:M. q IN nq ==> q IN group_carrier G`
  (LABEL_TAC "nqsub") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:M. q IN nq ==> q IN wq` (LABEL_TAC "nqw") THENL
   [X_GEN_TAC `q:M` THEN DISCH_TAC THEN EXPAND_TAC "wq" THEN
    REWRITE_TAC[IN_SETMUL_IMAGE_SMUL] THEN
    MAP_EVERY EXISTS_TAC [`q:M`; `group_id G:M`] THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    MP_TAC(ISPECL [`b:B ring`; `G:M group`; `sb:B->M->M`]
      MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_pow b (x:B) (SUC j)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> (sb:B->M->M) (ring_pow b x (SUC j)) z IN wq`
  (LABEL_TAC "imw") THENL
   [X_GEN_TAC `z:M` THEN DISCH_TAC THEN EXPAND_TAC "wq" THEN
    REWRITE_TAC[IN_SETMUL_IMAGE_SMUL] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:M`; `z:M`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a w. a IN ring_carrier r /\ w IN wq ==> (so:A->M->M) a w IN wq`
  (LABEL_TAC "wsmul") THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B ring`; `hb:A->B`; `G:M group`;
                   `so:A->M->M`; `sb:B->M->M`; `wq:M->bool`]
      MLTN_TOWER_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[submodule] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  (* zq = the y with x^j y in mo G, a b-submodule; G is finitely generated  *)
  (* over b.                                                                *)
  ABBREV_TAC
   `zq = {y | y IN group_carrier G /\
              (sb:B->M->M) (ring_pow b x j) y IN nq}` THEN
  SUBGOAL_THEN `submodule b (G:M group,sb:B->M->M) zq` ASSUME_TAC THENL
   [EXPAND_TAC "zq" THEN MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(zq:M->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "zq" THEN REWRITE_TAC[SUBSET_RESTRICT]; ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module b (G:M group,sb:B->M->M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLTN_TOWER_FINITELY_GENERATED THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `hb:A->B`; `so:A->M->M`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `j:num` THEN
  MP_TAC(ISPECL [`b:B ring`; `G:M group`; `sb:B->M->M`;
                 `group_carrier(G:M group)`; `zq:M->bool`; `x:B`]
    MODULE_NAKAYAMA_JACOBSON) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "zq" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[]] THEN
  ASM_SIMP_TAC[SUBMODULE_CARRIER; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  X_GEN_TAC `y:M` THEN DISCH_TAC THEN
  (* The vector y: the term c j x^j y of the sum lies in wq.                *)
  SUBGOAL_THEN `!i. (sb:B->M->M) (ring_pow b x i) y IN group_carrier G`
  (LABEL_TAC "pc") THENL
   [GEN_TAC THEN USE_THEN "sbc" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (so:A->M->M) ((c:num->A) i) ((sb:B->M->M) (ring_pow b x i) y) IN
        group_carrier G`
  (LABEL_TAC "tc") THENL
   [GEN_TAC THEN USE_THEN "soc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(so:A->M->M) ((c:num->A) j) ((sb:B->M->M) (ring_pow b x j) y) IN wq`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`G:M group`; `wq:M->bool`; `0..m`;
      `\i. (so:A->M->M) ((c:num->A) i) ((sb:B->M->M) (ring_pow b x i) y)`;
      `j:num`] MLTN_GROUP_SUM_TERM_IN_SUBGROUP)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i:num < j` THENL
     [USE_THEN "nqw" MATCH_MP_TAC THEN USE_THEN "nqinc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "low" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?d. i = SUC j + d`
     (X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THENL
     [REWRITE_TAC[GSYM LE_EXISTS] THEN
      UNDISCH_TAC `~(i:num = j)` THEN UNDISCH_TAC `~(i:num < j)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "wsmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(sb:B->M->M) (ring_pow b x (SUC j + d)) y =
      sb (ring_pow b x (SUC j)) (sb (ring_pow b x d) y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ADD] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
       (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
      ASM_SIMP_TAC[RING_POW];
      USE_THEN "imw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* So x^j y = (1 - cinv c j) x^j y + cinv (c j x^j y) lies in wq.         *)
  SUBGOAL_THEN `(sb:B->M->M) (ring_pow b x j) y IN wq` MP_TAC THENL
   [SUBGOAL_THEN
     `(sb:B->M->M) (ring_pow b x j) y =
      group_mul G
       (so (ring_sub r (ring_1 r) (ring_mul r cinv ((c:num->A) j)))
           (sb (ring_pow b x j) y))
       (so (ring_mul r cinv (c j)) (sb (ring_pow b x j) y))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(so:A->M->M)
          (ring_sub r (ring_1 r) (ring_mul r cinv ((c:num->A) j)))
          ((sb:B->M->M) (ring_pow b x j) y) =
        group_div G (sb (ring_pow b x j) y)
                    (so (ring_mul r cinv (c j)) (sb (ring_pow b x j) y))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:M group`; `so:A->M->M`]
          MODULE_1_SMUL) THEN
        MP_TAC(ISPECL [`r:A ring`; `G:M group`; `so:A->M->M`]
          MODULE_SUB_SMUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
          ASM_SIMP_TAC[th1; th2; RING_1; RING_MUL]));
        MATCH_MP_TAC(GROUP_RULE
         `(x:M) = group_mul G (group_div G x y) y`) THEN
        ASM_SIMP_TAC[RING_MUL]];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "nqw" MATCH_MP_TAC THEN USE_THEN "nqinc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(so:A->M->M) (ring_mul r cinv ((c:num->A) j))
        ((sb:B->M->M) (ring_pow b x j) y) =
      so cinv (so (c j) (sb (ring_pow b x j) y))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
       (ASSUME `module (r:A ring) (G:M group,so)`)) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "wsmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* x^j y = q + x^(j+1) z with q in mo G: then y - x z lies in zq.         *)
  EXPAND_TAC "wq" THEN REWRITE_TAC[IN_SETMUL_IMAGE_SMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:M` (X_CHOOSE_THEN `z:M`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ueq"))))) THEN
  SUBGOAL_THEN `(sb:B->M->M) x z IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sb:B->M->M) (ring_pow b x j) (group_div G y (sb x z)) = q`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_div G ((sb:B->M->M) (ring_pow b x j) y)
                  (sb (ring_pow b x (SUC j)) z)` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_div G ((sb:B->M->M) (ring_pow b x j) y)
                    (sb (ring_pow b x j) (sb x z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_DIV
         (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
        ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN REWRITE_TAC[ring_pow] THEN
        TRANS_TAC EQ_TRANS
         `(sb:B->M->M) x (sb (ring_pow b x j) z)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM
           (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
          ASM_REWRITE_TAC[];
          CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
           (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
          ASM_REWRITE_TAC[]]];
      USE_THEN "ueq" SUBST1_TAC THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_div G (group_mul G (x:M) y) y = x`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`group_div G y ((sb:B->M->M) x z)`; `z:M`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "zq" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_DIV];
    MATCH_MP_TAC(GROUP_RULE
     `(x:M) = group_mul G (group_div G x y) y`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Jacobson radical acts topologically nilpotently: for x in the         *)
(* Jacobson radical of b and every k some power of x maps G into mo^k G.     *)
(* With x^d1 G inside mo G: x^d1 is r-linear, so it maps mo^k G into mo^k    *)
(* (x^d1 G), which lies in mo^(k+1) G.                                       *)
(* ------------------------------------------------------------------------- *)

let MLTN_JACOBSON_TOPOLOGICALLY_NILPOTENT = prove
 (`!(r:A ring) mo (b:B ring) hb (G:M group) so sb x.
        maximal_ideal r mo /\ ring_homomorphism (r,b) hb /\
        module r (G,so) /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        finitely_generated_module r (G,so) /\
        x IN jacobson_radical b
        ==> !k. ?d. !y. y IN group_carrier G
                        ==> sb (ring_pow b x d) y IN
                            module_ideal_pow r (G,so) mo k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    X_CHOOSE_THEN `d1:num` (LABEL_TAC "one")
     (MATCH_MP MLTN_JACOBSON_POW_IN_IDEAL_MODULE th)) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier b /\ ring_ideal r (mo:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[JACOBSON_RADICAL_SUBSET; SUBSET; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_pow r (G:M group,so:A->M->M) mo 1 SUBSET group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:M group,so:A->M->M)`; `mo:A->bool`; `1`]
      MODULE_IDEAL_POW_SUBSET) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `0` THEN X_GEN_TAC `y:M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:M group,so:A->M->M)`; `mo:A->bool`]
      MODULE_IDEAL_POW_0) THEN
    MP_TAC(ISPECL [`b:B ring`; `G:M group`; `sb:B->M->M`] MODULE_1_SMUL) THEN
    ASM_SIMP_TAC[FST; ring_pow];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` (LABEL_TAC "ind")) THEN
  EXISTS_TAC `d1 + d:num` THEN X_GEN_TAC `y:M` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(sb:B->M->M) (ring_pow b x (d1 + d)) y =
    sb (ring_pow b x d1) (sb (ring_pow b x d) y)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD] THEN
    MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
     (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:M group,so:A->M->M)`;
                 `(G:M group,so:A->M->M)`; `mo:A->bool`;
                 `(sb:B->M->M) (ring_pow b x d1)`; `k:num`]
    MODULE_HOMOMORPHISM_IMAGE_MODULE_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLTN_TOWER_SMUL_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`b:B ring`; `hb:A->B`] THEN
    ASM_SIMP_TAC[RING_POW];
    REWRITE_TAC[FST] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `(sb:B->M->M) (ring_pow b x d1) (sb (ring_pow b x d) y) IN
    module_ideal_product r (G,so:A->M->M) (ideal_pow r mo k)
     (IMAGE (sb (ring_pow b x d1)) (group_carrier G))`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    USE_THEN "ind" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `(s:M->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
  REWRITE_TAC[ADD1] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:M group,so:A->M->M)`; `mo:A->bool`;
                 `k:num`; `1`] MODULE_IDEAL_POW_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL; FST] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  USE_THEN "one" ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 2. Corners: a maximal ideal with its idempotent, and idempotent   *)
(* splittings.                                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If ex lies in every maximal ideal of b other than mm and t lies in mm,    *)
(* then t ex lies in every maximal ideal: in the Jacobson radical.           *)
(* ------------------------------------------------------------------------- *)

let MLTN_IDEMPOTENT_MUL_IN_JACOBSON = prove
 (`!(b:B ring) mm ex t.
        maximal_ideal b mm /\ ex IN ring_carrier b /\
        (!J. maximal_ideal b J /\ ~(J = mm) ==> ex IN J) /\
        t IN mm
        ==> ring_mul b t ex IN jacobson_radical b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier b` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[jacobson_radical; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  X_GEN_TAC `J:B->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `J:B->bool = mm` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* For a maximal ideal mm of b with an idempotent ex that lies in every      *)
(* other maximal ideal, and t in mm: for every k some power of t maps the    *)
(* corner of ex into mo^k G. The element t ex lies in the Jacobson radical,  *)
(* and (t ex)^d ex = t^d ex.                                                 *)
(* ------------------------------------------------------------------------- *)

let MLTN_IDEMPOTENT_CORNER_TOPOLOGICALLY_NILPOTENT = prove
 (`!(r:A ring) mo (b:B ring) hb (G:M group) so sb mm ex t.
        maximal_ideal r mo /\ ring_homomorphism (r,b) hb /\
        module r (G,so) /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        finitely_generated_module r (G,so) /\
        maximal_ideal b mm /\ ex IN ring_carrier b /\
        ring_mul b ex ex = ex /\
        (!J. maximal_ideal b J /\ ~(J = mm) ==> ex IN J) /\
        t IN mm
        ==> !k. ?d. !v. v IN ihara_corner_submodule (G,sb) ex
                        ==> sb (ring_pow b t d) v IN
                            module_ideal_pow r (G,so) mo k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier b` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `b:B ring`; `hb:A->B`;
                 `G:M group`; `so:A->M->M`; `sb:B->M->M`;
                 `ring_mul b (t:B) ex`]
    MLTN_JACOBSON_TOPOLOGICALLY_NILPOTENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLTN_IDEMPOTENT_MUL_IN_JACOBSON THEN
    EXISTS_TAC `mm:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ihara_corner_submodule; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `v:M` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(sb:B->M->M) (ring_pow b t d) (sb ex v) =
    sb (ring_pow b (ring_mul b t ex) d) (sb ex v)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(sb:B->M->M) (ring_mul b (ring_pow b t d) ex) v` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
       (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`b:B ring`; `t:B`; `ex:B`; `d:num`]
      IHARA_POW_MUL_IDEMPOTENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
     (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(MATCH_MP MODULE_SMUL
     (ASSUME `module (b:B ring) (G:M group,sb)`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for an idempotent splitting (e,mb) of b, an index i < n and t in *)
(* mb i: the form of IHARA_EXISTS_POW_SMUL_CORNER_IN_MODULE_IDEAL_POW with a *)
(* finitely generated module in the place of a finite algebra.               *)
(* ------------------------------------------------------------------------- *)

let MLTN_SPLITTING_CORNER_TOPOLOGICALLY_NILPOTENT = prove
 (`!(r:A ring) mo (b:B ring) hb (G:M group) so sb n e mb i t.
        maximal_ideal r mo /\ ring_homomorphism (r,b) hb /\
        module r (G,so) /\ module b (G,sb) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> sb (hb a) y = so a y) /\
        finitely_generated_module r (G,so) /\
        ihara_idempotent_splitting b n e mb /\ i < n /\ t IN mb i
        ==> !k. ?d. !v. v IN ihara_corner_submodule (G,sb) (e i)
                        ==> sb (ring_pow b t d) v IN
                            module_ideal_pow r (G,so) mo k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [ihara_idempotent_splitting]) THEN
  MATCH_MP_TAC MLTN_IDEMPOTENT_CORNER_TOPOLOGICALLY_NILPOTENT THEN
  MAP_EVERY EXISTS_TAC [`hb:A->B`; `(mb:num->B->bool) i`] THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL THEN
  MAP_EVERY EXISTS_TAC [`b:B ring`; `n:num`; `mb:num->B->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The form for a ring b of maps of G into itself that acts by evaluation    *)
(* (module b (G,I)), at one vector v: if t lies in mb i, then for every k    *)
(* some power of t maps the component e i v into mo^k G. It is the converse  *)
(* of MLRC_SPLITTING_NILPOTENT_IN_MAXIMAL (FLT/ml_p_refine_coh.ml) and       *)
(* has the hypotheses of that lemma; local_ring r, noetherian_ring r and     *)
(* t IN ring_carrier b are not used.                                         *)
(* ------------------------------------------------------------------------- *)

let MLRR_CORNER_TOPNILPOTENT = prove
 (`!(r:A ring) mo (b:(M->M)ring) hb (G:M group) so n e mb i t v.
        local_ring r /\ noetherian_ring r /\ maximal_ideal r mo /\
        ring_homomorphism(r,b) hb /\ module r (G,so) /\ module b (G,I) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> hb a y = so a y) /\
        finitely_generated_module r (G,so) /\
        ihara_idempotent_splitting b n e mb /\ i < n /\
        t IN ring_carrier b /\ v IN group_carrier G /\
        t IN mb i
        ==> !k. ?d. ring_pow b t d (e i v) IN
                    module_ideal_pow r (G,so) mo k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `b:(M->M)ring`; `hb:A->M->M`;
                 `G:M group`; `so:A->M->M`; `I:(M->M)->M->M`; `n:num`;
                 `e:num->M->M`; `mb:num->(M->M)->bool`; `i:num`; `t:M->M`]
    MLTN_SPLITTING_CORNER_TOPOLOGICALLY_NILPOTENT) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:num` THEN
  REWRITE_TAC[ihara_corner_submodule; FORALL_IN_IMAGE; I_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_topnil_saved_interface;;
type_invention_error := ml_p_topnil_saved_tie;;
