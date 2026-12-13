(* ========================================================================= *)
(* THE FITTING DECOMPOSITION OF A FINITELY GENERATED MODULE OVER A COMPLETE  *)
(* LOCAL RING WITH RESPECT TO AN ENDOMORPHISM (general algebra; the cut of a *)
(* module of modular symbols by an operator is its use in modularity         *)
(* lifting).                                                                 *)
(*                                                                           *)
(* Let r be a noetherian ring that is complete for a maximal ideal mo, (G,e) *)
(* a finitely generated r-module and f an r-linear endomorphism of G. Two    *)
(* subsets of G are defined without any choice:                              *)
(*                                                                           *)
(*   module_stable_image G f          the x that lie in the image of every   *)
(*                                    iterate of f;                          *)
(*   module_topnil_part r (G,e) mo f  the x on which f is topologically      *)
(*                                    nilpotent: for every k some iterate of *)
(*                                    f maps x into mo^k G.                  *)
(*                                                                           *)
(* and the map module_fitting_projection r (G,e) mo f, which sends x to the  *)
(* element a of the stable image with x - a in the topologically nilpotent   *)
(* part.                                                                     *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  MLCUT_SPLITTING_ELEMENT_IDEMPOTENT (rings): in a ring b with an          *)
(*    idempotent splitting, every element s has an idempotent c such that s  *)
(*    is invertible on the corner of c (t s c = c for some t) and            *)
(*    s (1 - c) lies in the Jacobson radical.                                *)
(*  MLCUT_FITTING: G is the direct sum of the stable image and the           *)
(*    topologically nilpotent part; the projection c onto the first along    *)
(*    the second lies in the bicommutant of f (it is r-linear and commutes   *)
(*    with every r-linear endomorphism that commutes with f); f is bijective *)
(*    on the stable image, with an inverse t in the bicommutant; on the      *)
(*    topologically nilpotent part the iterates of f tend to 0 uniformly.    *)
(*  MLCUT_COMMUTES: an endomorphism that commutes with f commutes with c.    *)
(*  MLCUT_INTERTWINE: a homomorphism h : G -> G' with f' o h = u (h o f) for *)
(*    a unit u of r carries the decomposition of G into that of G':          *)
(*    c' o h = h o c.                                                        *)
(*  MLCUT_UNIT_EIGENVECTOR: a vector x with f x = u x for a unit u lies in   *)
(*    the stable image.                                                      *)
(*  MLCUT_TWO_SIDED_ORTHOGONAL, MLCUT_TWO_SIDED: for a bilinear form bf on   *)
(*    G with values in r and endomorphisms fl, fr that are adjoint for it,   *)
(*    bf (fl x) y = bf x (fr y): the stable image of fl is orthogonal on the *)
(*    left to the topologically nilpotent part of fr, the topologically      *)
(*    nilpotent part of fl to the stable image of fr; the projections of fl  *)
(*    and fr are adjoint; a form that is left nondegenerate and left         *)
(*    representable on G is so between the stable image of fl and that of    *)
(*    fr. No symmetry of bf is used; fl = fr is the case of an endomorphism  *)
(*    that is self-adjoint on both sides. (For a form that is not symmetric  *)
(*    and an endomorphism g, "left adjoint of g, then g" and "right adjoint  *)
(*    of g, then g" are such a pair fl, fr; they need not be equal.)         *)
(*                                                                           *)
(* HOW THE PROOFS GO. The bicommutant b of f (module_bicommutant: the        *)
(* r-linear endomorphisms that commute with every r-linear endomorphism      *)
(* commuting with f) is a commutative ring, finite over r                    *)
(* (FINITE_ALGEBRA_MODULE_BICOMMUTANT_SUBRING), so it has an idempotent      *)
(* splitting (IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE). The sum c of the *)
(* idempotents of the maximal ideals that do not contain f is an idempotent  *)
(* that lies in exactly the maximal ideals that contain f; so f + (1 - c)    *)
(* lies in no maximal ideal and is a unit, which gives t, and f (1 - c) lies *)
(* in every maximal ideal: its powers map G into mo^k G                      *)
(* (MLTN_JACOBSON_TOPOLOGICALLY_NILPOTENT), and (f (1 - c))^d (1 - c) =      *)
(* f^d (1 - c). The image of c is the stable image and its kernel is the     *)
(* topologically nilpotent part because the intersection of the mo^k G is 0  *)
(* (Krull's intersection theorem, KRULL_INTERSECTION_JACOBSON).              *)
(*                                                                           *)
(* The file defines three constants, pins the numeral priorities after its   *)
(* needs lines and restores the interface at its end.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 26 theorems of this file are kept.  *)

let ml_aut_cut_alg_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLTN_JACOBSON_TOPOLOGICALLY_NILPOTENT; with it IHARA_POW_MUL_IDEMPOTENT
   (FLT/iharacornerpow.ml), ihara_idempotent_splitting
   (FLT/iharacorner.ml), the bicommutant of a family
   (Library/linear_algebra.ml), module_ideal_pow and Krull's intersection
   theorem (Algebra/completion.ml) *)
needs "FLT/ml_p_topnil.ml";;
type_invention_error := false;;
(* IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE *)
needs "FLT/iharasplit.ml";;
type_invention_error := false;;
(* FINITE_ALGEBRA_MODULE_BICOMMUTANT_SUBRING *)
needs "FLT/twringfinite.ml";;
type_invention_error := true;;

let ml_aut_cut_alg_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. Rings with an idempotent splitting.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An idempotent c and its complement 1 - c.                                 *)
(* ------------------------------------------------------------------------- *)

let MLCUT_IDEMPOTENT_COMPLEMENT = prove
 (`!(b:A ring) c.
        c IN ring_carrier b /\ ring_mul b c c = c
        ==> ring_add b c (ring_sub b (ring_1 b) c) = ring_1 b /\
            ring_mul b c (ring_sub b (ring_1 b) c) = ring_0 b /\
            ring_mul b (ring_sub b (ring_1 b) c) (ring_sub b (ring_1 b) c) =
            ring_sub b (ring_1 b) c`,
  W(fun (_,w) -> ACCEPT_TAC(RING_RULE w)));;

(* ------------------------------------------------------------------------- *)
(* The product of one idempotent of a splitting with the sum of some of the  *)
(* idempotents.                                                              *)
(* ------------------------------------------------------------------------- *)

let MLCUT_SPLITTING_MUL_SUM = prove
 (`!(b:A ring) n e mb ks i.
        ihara_idempotent_splitting b n e mb /\
        FINITE ks /\ (!j. j IN ks ==> j < n) /\ i < n
        ==> ring_mul b (e i) (ring_sum b ks e) =
            if i IN ks then e i else ring_0 b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ihara_idempotent_splitting] THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum b ks (\j. ring_mul b ((e:num->A) i) (e j))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum b ks (\j. if j = i then (e:num->A) i else ring_0 b)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the idempotents of a set ks of indices of a splitting is an    *)
(* idempotent that lies in the maximal ideal of index j exactly when j is    *)
(* not in ks.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLCUT_SPLITTING_SUM_IDEMPOTENT = prove
 (`!(b:A ring) n e mb ks.
        ihara_idempotent_splitting b n e mb /\
        FINITE ks /\ (!j. j IN ks ==> j < n)
        ==> ring_sum b ks e IN ring_carrier b /\
            ring_mul b (ring_sum b ks e) (ring_sum b ks e) =
            ring_sum b ks e /\
            (!j. j < n ==> (ring_sum b ks e IN mb j <=> ~(j IN ks)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL [`b:A ring`; `n:num`; `e:num->A`; `mb:num->A->bool`;
                 `ks:num->bool`] MLCUT_SPLITTING_MUL_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ms") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [ihara_idempotent_splitting]) THEN
  SUBGOAL_THEN `!a. a IN ks ==> (e:num->A) a IN ring_carrier b`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`b:A ring`; `e:num->A`; `ring_sum b ks (e:num->A)`;
                   `ks:num->bool`] RING_SUM_RMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `i < n` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "ms" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal b ((mb:num->A->bool) j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  ASM_CASES_TAC `(j:num) IN ks` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(e:num->A) j IN mb j` MP_TAC THENL
     [USE_THEN "ms" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[];
      ASM_MESON_TAC[]];
    MP_TAC(ISPECL [`b:A ring`; `\x:A. x IN (mb:num->A->bool) j`;
                   `e:num->A`; `ks:num->bool`] RING_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_RING_IDEAL_0];
      ASM_SMT_TAC[IN_RING_IDEAL_ADD];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `i < n /\ ~(i:num = j)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_MESON_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Two identities of rings for the next proof.                               *)
(* ------------------------------------------------------------------------- *)

let MLCUT_ADD_SUB_FACTS = prove
 (`!(b:A ring) s d.
        s IN ring_carrier b /\ d IN ring_carrier b
        ==> ring_sub b (ring_add b s d) s = d /\
            ring_sub b (ring_add b s d) d = s`,
  W(fun (_,w) -> ACCEPT_TAC(RING_RULE w)));;

let MLCUT_UNIT_CORNER = prove
 (`!(b:A ring) t s c d.
        t IN ring_carrier b /\ s IN ring_carrier b /\
        c IN ring_carrier b /\ d IN ring_carrier b /\
        ring_mul b t (ring_add b s d) = ring_1 b /\
        ring_mul b c d = ring_0 b
        ==> ring_mul b (ring_mul b t s) c = c`,
  W(fun (_,w) -> ACCEPT_TAC(RING_RULE w)));;

(* ------------------------------------------------------------------------- *)
(* THE IDEMPOTENT OF AN ELEMENT. In a ring with an idempotent splitting,     *)
(* every element s has an idempotent c with: s is invertible on the corner   *)
(* of c, and s (1 - c) lies in the Jacobson radical. c is the sum of the     *)
(* idempotents of the maximal ideals that do not contain s: it lies in       *)
(* exactly the maximal ideals that contain s, and 1 - c in the others; so    *)
(* s + (1 - c) lies in no maximal ideal and s (1 - c) in all of them.        *)
(* ------------------------------------------------------------------------- *)

let MLCUT_SPLITTING_ELEMENT_IDEMPOTENT = prove
 (`!(b:A ring) n e mb s.
        ihara_idempotent_splitting b n e mb /\ s IN ring_carrier b
        ==> ?c t. c IN ring_carrier b /\ t IN ring_carrier b /\
                  ring_mul b c c = c /\
                  ring_mul b (ring_mul b t s) c = c /\
                  ring_mul b s (ring_sub b (ring_1 b) c) IN
                  jacobson_radical b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`b:A ring`; `n:num`; `e:num->A`; `mb:num->A->bool`;
                 `{i | i < n /\ ~((s:A) IN mb i)}`]
    MLCUT_SPLITTING_SUM_IDEMPOTENT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:num | i < n}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_sum b {i | i < n /\ ~((s:A) IN mb i)} (e:num->A)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [ihara_idempotent_splitting]) THEN
  ABBREV_TAC `d = ring_sub b (ring_1 b) (c:A)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier b` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC RING_SUB THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:A ring`; `c:A`] MLCUT_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m. maximal_ideal b m ==> ((c:A) IN m <=> s IN m)`
  (LABEL_TAC "cm") THENL
   [SUBGOAL_THEN `!i. i < n ==> ((c:A) IN mb i <=> s IN mb i)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. maximal_ideal b m ==> ((d:A) IN m <=> ~(s IN m))`
  (LABEL_TAC "dm") THENL
   [X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    USE_THEN "cm" (MP_TAC o SPEC `m:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
    REWRITE_TAC[prime_ideal; PROPER_IDEAL] THEN STRIP_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_add b (c:A) d IN m` MP_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`c:A`; `d:A`]) THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  ABBREV_TAC `y = ring_add b (s:A) d` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier b` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:A ring`; `s:A`; `d:A`] MLCUT_ADD_SUB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit b (y:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:A ring`; `y:A`] MAXIMAL_CONTAINING_IDEAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    ASM_CASES_TAC `(s:A) IN m` THENL
     [SUBGOAL_THEN `ring_sub b (y:A) s IN m` MP_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      SUBGOAL_THEN `ring_sub b (y:A) d IN m` MP_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:A`; `ring_inv b (y:A)`] THEN
  ASM_SIMP_TAC[RING_INV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLCUT_UNIT_CORNER THEN EXISTS_TAC `d:A` THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  REWRITE_TAC[jacobson_radical; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ASM_CASES_TAC `(s:A) IN m` THENL
   [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SMT_TAC[]]);;

(* ========================================================================= *)
(* Section 2. Iterates of an endomorphism and the bicommutant of one         *)
(* endomorphism.                                                             *)
(* ========================================================================= *)

let MLCUT_ENDO_FACTS = prove
 (`!r (G:B group) (e:A->B->B) h.
        module_homomorphism r ((G,e),(G,e)) h
        ==> (!x. x IN group_carrier G ==> h x IN group_carrier G) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> h(group_mul G x y) = group_mul G (h x) (h y)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> h(group_div G x y) = group_div G (h x) (h y)) /\
            h(group_id G) = group_id G /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier G
                   ==> h(e a x) = e a (h x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

let MLCUT_ITER_HOMOMORPHISM = prove
 (`!r (G:B group) (e:A->B->B) f n.
        module_homomorphism r ((G,e),(G,e)) f
        ==> module_homomorphism r ((G,e),(G,e)) (ITER n f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[ITER_POINTLESS; I_DEF; MODULE_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The iterates of two endomorphisms that commute on G commute on G, and an  *)
(* endomorphism commutes with the iterates of one that it commutes with.     *)
(* ------------------------------------------------------------------------- *)

let MLCUT_ITER_COMMUTES = prove
 (`!r (G:B group) (e:A->B->B) f h.
        module_homomorphism r ((G,e),(G,e)) f /\
        module_homomorphism r ((G,e),(G,e)) h /\
        (!x. x IN group_carrier G ==> h(f x) = f(h x))
        ==> !n x. x IN group_carrier G
                  ==> h(ITER n f x) = ITER n f (h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MLCUT_ITER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "it") THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "it" (MP_TAC o MATCH_MP MLCUT_ENDO_FACTS o SPEC `n:num`) THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bicommutant of an endomorphism of a finitely generated module over a  *)
(* noetherian ring is a finite algebra.                                      *)
(* ------------------------------------------------------------------------- *)

let MLCUT_BICOMMUTANT_FINITE = prove
 (`!r (G:B group) (e:A->B->B) f.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) f
        ==> finite_algebra (r,module_bicommutant r (G,e) f)
                           (\a. RESTRICTION (group_carrier G) (e a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MODULE_BICOMMUTANT_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{f:B->B}`;
                 `ring_carrier(module_bicommutant_family r
                    (G:B group,e:A->B->B) {f})`]
    FINITE_ALGEBRA_MODULE_BICOMMUTANT_SUBRING) THEN
  REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER;
              MODULE_BICOMMUTANT_FAMILY_SING] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `module_bicommutant r (G:B group,e:A->B->B) f`;
                   `\a:A. RESTRICTION (group_carrier (G:B group))
                                      ((e:A->B->B) a)`; `a:A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The elements of a ring that acts on G by evaluation (module b (G,I)):     *)
(* products, differences and 1 are computed pointwise.                       *)
(* ------------------------------------------------------------------------- *)

let MLCUT_EVALUATION_MODULE = prove
 (`!(b:(B->B)ring) (G:B group).
        module b (G,I)
        ==> (!c x. c IN ring_carrier b /\ x IN group_carrier G
                   ==> c x IN group_carrier G) /\
            (!c d x. c IN ring_carrier b /\ d IN ring_carrier b /\
                     x IN group_carrier G
                     ==> ring_mul b c d x = c(d x)) /\
            (!c d x. c IN ring_carrier b /\ d IN ring_carrier b /\
                     x IN group_carrier G
                     ==> ring_sub b c d x = group_div G (c x) (d x)) /\
            (!x. x IN group_carrier G ==> ring_1 b x = x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SMUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SUB_SMUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
  REWRITE_TAC[I_THM] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 3. The stable image, the topologically nilpotent part, and the    *)
(* decomposition.                                                            *)
(* ========================================================================= *)

let module_stable_image = new_definition
 `module_stable_image (G:B group) (f:B->B) =
        {x | x IN group_carrier G /\
             !n. ?y. y IN group_carrier G /\ ITER n f y = x}`;;

let module_topnil_part = new_definition
 `module_topnil_part (r:A ring) (G:B group,e:A->B->B) j (f:B->B) =
        {x | x IN group_carrier G /\
             !k. ?n. ITER n f x IN module_ideal_pow r (G,e) j k}`;;

let module_fitting_projection = new_definition
 `module_fitting_projection (r:A ring) (G:B group,e:A->B->B) j (f:B->B) =
        RESTRICTION (group_carrier G)
         (\x. @a. a IN module_stable_image G f /\
                  group_div G x a IN module_topnil_part r (G,e) j f)`;;

(* ------------------------------------------------------------------------- *)
(* The core: an idempotent c and an element t of the bicommutant of f with   *)
(* t o f o c = c, and f topologically nilpotent on the image of 1 - c,       *)
(* uniformly. From the idempotent of the element f of the bicommutant.       *)
(* ------------------------------------------------------------------------- *)

let MLCUT_FITTING_CORE = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) f.
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) f
        ==> ?c t. c IN ring_carrier(module_bicommutant r (G,e) f) /\
                  t IN ring_carrier(module_bicommutant r (G,e) f) /\
                  (!x. x IN group_carrier G ==> c(c x) = c x) /\
                  (!x. x IN group_carrier G ==> t(f(c x)) = c x) /\
                  (!k. ?d. !x. x IN group_carrier G
                               ==> ITER d f (group_div G x (c x)) IN
                                   module_ideal_pow r (G,e) mo k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MLCUT_BICOMMUTANT_FINITE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MODULE_BICOMMUTANT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MODULE_BICOMMUTANT_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `bic = module_bicommutant r (G:B group,e:A->B->B) f` THEN
  ABBREV_TAC `f0 = RESTRICTION (group_carrier (G:B group)) (f:B->B)` THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `bic:(B->B)ring`;
    `\a:A. RESTRICTION (group_carrier (G:B group)) ((e:A->B->B) a)`;
    `mo:A->bool`] IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `es:num->B->B`
    (X_CHOOSE_THEN `mb:num->(B->B)->bool` ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`bic:(B->B)ring`; `n:num`; `es:num->B->B`;
                 `mb:num->(B->B)->bool`; `f0:B->B`]
    MLCUT_SPLITTING_ELEMENT_IDEMPOTENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->B` (X_CHOOSE_THEN `t:B->B`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`c:B->B`; `t:B->B`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let cj = CONJUNCTS(MATCH_MP MLCUT_EVALUATION_MODULE th) in
    LABEL_TAC "ev" (el 0 cj) THEN LABEL_TAC "mul" (el 1 cj) THEN
    LABEL_TAC "sub" (el 2 cj) THEN LABEL_TAC "one" (el 3 cj)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul bic (c:B->B) c x = c(c x)` MP_TAC THENL
     [USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:B->B) x IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "ev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f0:B->B) ((c:B->B) x) = f(c x)` ASSUME_TAC THENL
     [EXPAND_TAC "f0" THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul bic (ring_mul bic t f0) (c:B->B) x = t(f0(c x))`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul bic (t:B->B) f0 ((c:B->B) x)` THEN
      CONJ_TAC THEN
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> ring_sub bic (ring_1 bic) (c:B->B) x = group_div G x (c x)`
  (LABEL_TAC "cp") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "sub" (fun th -> ASM_SIMP_TAC[th; RING_1]) THEN
    USE_THEN "one" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bic:(B->B)ring`; `c:B->B`] MLCUT_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c' = ring_sub bic (ring_1 bic) (c:B->B)` THEN
  SUBGOAL_THEN `(c':B->B) IN ring_carrier bic` ASSUME_TAC THENL
   [EXPAND_TAC "c'" THEN MATCH_MP_TAC RING_SUB THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `mo:A->bool`; `bic:(B->B)ring`;
    `\a:A. RESTRICTION (group_carrier (G:B group)) ((e:A->B->B) a)`;
    `G:B group`; `e:A->B->B`; `I:(B->B)->B->B`;
    `ring_mul bic (f0:B->B) c'`]
    MLTN_JACOBSON_TOPOLOGICALLY_NILPOTENT) THEN
  ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c':B->B) x IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "ev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "cp" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `d:num`;
                 `(c':B->B) x`] MODULE_BICOMMUTANT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_pow bic (f0:B->B) d (c' x) =
    ring_pow bic (ring_mul bic f0 c') d (c' x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`bic:(B->B)ring`; `f0:B->B`; `c':B->B`; `d:num`]
      IHARA_POW_MUL_IDEMPOTENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
    USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th; RING_POW; RING_MUL]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms respect the filtration by the powers of an ideal; over a    *)
(* ring that is complete for a maximal ideal mo the filtration of a finitely *)
(* generated module by the powers of mo is separated (Krull).                *)
(* ------------------------------------------------------------------------- *)

let MLCUT_IDEAL_POW_ENDO = prove
 (`!r (G:B group) (e:A->B->B) j h k x.
        module r (G,e) /\ ring_ideal r j /\
        module_homomorphism r ((G,e),(G,e)) h /\
        x IN module_ideal_pow r (G,e) j k
        ==> h x IN module_ideal_pow r (G,e) j k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(G:B group,e:A->B->B)`; `j:A->bool`; `h:B->B`; `k:num`]
    MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MLCUT_KRULL = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) x.
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        (!k. x IN module_ideal_pow r (G,e) mo k)
        ==> x = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `mo:A->bool`; `x:B`]
    KRULL_INTERSECTION_JACOBSON) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An idempotent c that commutes with f and with t, where t commutes with f  *)
(* and t o f o c = c: on the image of c the iterates of t invert those of f. *)
(* ------------------------------------------------------------------------- *)

let MLCUT_CORNER_INVERSE = prove
 (`!r (G:B group) (e:A->B->B) f c t.
        module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) f /\
        module_homomorphism r ((G,e),(G,e)) c /\
        module_homomorphism r ((G,e),(G,e)) t /\
        (!x. x IN group_carrier G ==> c(f x) = f(c x)) /\
        (!x. x IN group_carrier G ==> c(t x) = t(c x)) /\
        (!x. x IN group_carrier G ==> f(t x) = t(f x)) /\
        (!x. x IN group_carrier G ==> t(f(c x)) = c x)
        ==> !n w. w IN group_carrier G /\ c w = w
                  ==> ITER n t w IN group_carrier G /\
                      c(ITER n t w) = ITER n t w /\
                      ITER n f (ITER n t w) = w /\
                      ITER n t (ITER n f w) = w`,
  let closed v =
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; v]
      MLCUT_ENDO_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)
  and commutes v w lab =
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; v; w]
      MLCUT_ITER_COMMUTES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC lab) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  closed `f:B->B` THEN closed `t:B->B` THEN
  commutes `f:B->B` `f:B->B` "ff" THEN commutes `t:B->B` `t:B->B` "tt" THEN
  commutes `f:B->B` `c:B->B` "cf" THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier G ==> ITER n (f:B->B) x IN group_carrier G`
  (LABEL_TAC "fG") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `n:num`;
                   `x:B`] MODULE_BICOMMUTANT_POW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G /\ (c:B->B) x = x ==> (t:B->B)(f x) = x`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      can (find_term ((=) `(t:B->B)(f((c:B->B) x))`))
          (snd(strip_forall(concl th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[ITER] THEN SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[ITER] THEN REPEAT CONJ_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE DECOMPOSITION. The projection onto the stable image along the         *)
(* topologically nilpotent part lies in the bicommutant of f; f is bijective *)
(* on the stable image with an inverse in the bicommutant; on the            *)
(* topologically nilpotent part the iterates of f tend to 0 uniformly.       *)
(* ------------------------------------------------------------------------- *)

let MLCUT_FITTING = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) f.
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) f
        ==> module_fitting_projection r (G,e) mo f IN
            ring_carrier(module_bicommutant r (G,e) f) /\
            (!x. x IN group_carrier G
                 ==> module_fitting_projection r (G,e) mo f x IN
                     module_stable_image G f /\
                     group_div G x (module_fitting_projection r (G,e) mo f x)
                     IN module_topnil_part r (G,e) mo f) /\
            (!x. x IN module_stable_image G f
                 ==> module_fitting_projection r (G,e) mo f x = x) /\
            (!x. x IN module_topnil_part r (G,e) mo f
                 ==> module_fitting_projection r (G,e) mo f x = group_id G) /\
            (?t. t IN ring_carrier(module_bicommutant r (G,e) f) /\
                 !x. x IN module_stable_image G f
                     ==> t x IN module_stable_image G f /\
                         t(f x) = x /\ f(t x) = x) /\
            (!k. ?d. !x n. x IN module_topnil_part r (G,e) mo f /\ d <= n
                           ==> ITER n f x IN module_ideal_pow r (G,e) mo k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                 `f:B->B`] MLCUT_FITTING_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->B` (X_CHOOSE_THEN `t:B->B` MP_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MODULE_BICOMMUTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM]) THEN
  DISCH_THEN(fun th -> let cj = CONJUNCTS th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cj))
     ["ce",0; "cm",1; "cb",2; "te",3; "tm",4; "tb",5;
      "p1",6; "p2",7; "p3",8]) THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (c:B->B)(f x) = f(c x)`
  (LABEL_TAC "cf") THENL
   [USE_THEN "cb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (t:B->B)(f x) = f(t x)`
  (LABEL_TAC "tf") THENL
   [USE_THEN "tb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (c:B->B)(t x) = t(c x)`
  (LABEL_TAC "ct") THENL
   [USE_THEN "cb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "tf" (fun th -> LABEL_TAC "ft" (GSYM th)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->B`]
    MLCUT_ENDO_FACTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MLCUT_ENDO_FACTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->B`]
    MLCUT_ENDO_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `c:B->B`]
    MLCUT_ITER_COMMUTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cfn") THEN
  SUBGOAL_THEN
   `(!n. module_homomorphism r ((G:B group,e:A->B->B),(G,e))
                             (ITER n (f:B->B))) /\
    (!n. module_homomorphism r ((G:B group,e:A->B->B),(G,e))
                             (ITER n (t:B->B)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC MLCUT_ITER_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `c:B->B`;
                 `t:B->B`] MLCUT_CORNER_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ci") THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (c:B->B) x IN module_stable_image G f`
  (LABEL_TAC "a2") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[module_stable_image; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `n:num` THEN EXISTS_TAC `ITER n (t:B->B) ((c:B->B) x)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> group_div G x ((c:B->B) x) IN
            module_topnil_part (r:A ring) (G,e) mo f`
  (LABEL_TAC "b0") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[module_topnil_part; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN
    X_GEN_TAC `k:num` THEN USE_THEN "p3" (MP_TAC o SPEC `k:num`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN module_topnil_part (r:A ring) (G,e) mo f
        ==> (c:B->B) x = group_id G`
  (LABEL_TAC "c1") THENL
   [REWRITE_TAC[module_topnil_part; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    STRIP_TAC THEN MATCH_MP_TAC MLCUT_KRULL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `mo:A->bool`; `e:A->B->B`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `n:num` o SPEC `k:num`) THEN
    SUBGOAL_THEN `(c:B->B) x = ITER n t (c (ITER n f x))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC MLCUT_IDEAL_POW_ENDO THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MLCUT_IDEAL_POW_ENDO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN module_stable_image G f ==> (c:B->B) x = x`
  (LABEL_TAC "c2") THENL
   [REWRITE_TAC[module_stable_image; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `group_div G x ((c:B->B) x) = group_id G` MP_TAC THENL
     [MATCH_MP_TAC MLCUT_KRULL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `mo:A->bool`; `e:A->B->B`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN
      USE_THEN "p3" (X_CHOOSE_TAC `d:num` o SPEC `k:num`) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `d:num`) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `x:B`)) THEN
      SUBGOAL_THEN
       `group_div G (ITER d f y) ((c:B->B) (ITER d f y)) =
        ITER d f (group_div G y (c y))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `ITER d (f:B->B)`] MLCUT_ENDO_FACTS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`y:B`; `(c:B->B) y`] o el 2 o
                   CONJUNCTS) THEN
        ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`G:B group`; `x:B`; `(c:B->B) x`] GROUP_DIV_EQ_ID) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_fitting_projection r (G:B group,e:A->B->B) mo f = c`
  SUBST1_TAC THENL
   [REWRITE_TAC[module_fitting_projection; RESTRICTION_UNIQUE] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `a:B` THEN REWRITE_TAC[] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(a:B) IN group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC `(a:B) IN module_stable_image G f` THEN
        SIMP_TAC[module_stable_image; IN_ELIM_THM];
        ALL_TAC] THEN
      USE_THEN "c1" (MP_TAC o SPEC `group_div G x (a:B)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "c2" (MP_TAC o SPEC `a:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `t:B->B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:B) IN module_stable_image G f` THEN
      SIMP_TAC[module_stable_image; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "c2" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "p2" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    USE_THEN "ct" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    USE_THEN "ft" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "a2" (MP_TAC o SPEC `(t:B->B) x`) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
      `!x:B. x IN group_carrier G ==> (t:B->B) x IN group_carrier G`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  USE_THEN "p3" (X_CHOOSE_TAC `d:num` o SPEC `k:num`) THEN
  EXISTS_TAC `d:num` THEN MAP_EVERY X_GEN_TAC [`x:B`; `n:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B) IN module_topnil_part (r:A ring) (G,e) mo f` THEN
    SIMP_TAC[module_topnil_part; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "c1" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `group_div G (x:B) (group_id G) = x` ASSUME_TAC THENL
   [REWRITE_TAC[group_div; GROUP_INV_ID] THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ITER n (f:B->B) x = ITER (n - d) f (ITER d f x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ITER_ADD] THEN AP_THM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MLCUT_IDEAL_POW_ENDO THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]);;


(* ========================================================================= *)
(* Section 4. Endomorphisms that commute with f, homomorphisms that          *)
(* intertwine two endomorphisms up to a unit, and eigenvectors with a unit   *)
(* eigenvalue.                                                               *)
(* ========================================================================= *)

let MLCUT_GROUP_DIV_MUL = prove
 (`!(G:B group) x a.
        x IN group_carrier G /\ a IN group_carrier G
        ==> group_mul G (group_div G x a) a = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The iterates of an endomorphism: closed, linear.                          *)
(* ------------------------------------------------------------------------- *)

let MLCUT_ITER_FACTS = prove
 (`!r (G:B group) (e:A->B->B) f n.
        module_homomorphism r ((G,e),(G,e)) f
        ==> (!y. y IN group_carrier G ==> ITER n f y IN group_carrier G) /\
            (!a y. a IN ring_carrier r /\ y IN group_carrier G
                   ==> ITER n f (e a y) = e a (ITER n f y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `ITER n (f:B->B)`]
    MLCUT_ENDO_FACTS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MLCUT_ITER_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

let MLCUT_SMUL_INVERSE_POW = prove
 (`!r (G:B group) (e:A->B->B) u n z.
        module r (G,e) /\ ring_unit r u /\ z IN group_carrier G
        ==> e (ring_pow r (ring_inv r u) n) (e (ring_pow r u n) z) = z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_pow r (ring_inv r (u:A)) n IN ring_carrier r /\
    ring_pow r u n IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r (ring_inv r u) n) (ring_pow r (u:A) n) = ring_1 r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; RING_MUL_LINV; RING_POW_ONE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ring_pow r (ring_inv r u) n:A`; `ring_pow r (u:A) n`; `z:B`] o
   MATCH_MP MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MODULE_ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A vector on which f is a unit scalar lies in the stable image of f.       *)
(* ------------------------------------------------------------------------- *)

let MLCUT_UNIT_EIGENVECTOR = prove
 (`!r (G:B group) (e:A->B->B) f u x.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        ring_unit r u /\ x IN group_carrier G /\ f x = e u x
        ==> x IN module_stable_image G f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MLCUT_ITER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "it") THEN
  SUBGOAL_THEN `!n. ITER n (f:B->B) x = e (ring_pow r (u:A) n) x`
  (LABEL_TAC "pw") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_ALT; ring_pow] THENL
     [MODULE_ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN USE_THEN "it" (fun th -> ASM_SIMP_TAC[th]) THEN
      MODULE_ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  REWRITE_TAC[module_stable_image; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  EXISTS_TAC `(e:A->B->B) (ring_pow r (ring_inv r u) n) x` THEN
  SUBGOAL_THEN `ring_pow r (ring_inv r (u:A)) n IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_INV]; ALL_TAC] THEN
  CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "it" (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC MLCUT_SMUL_INVERSE_POW THEN EXISTS_TAC `G:B group` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism h : G -> G' with f' o h = u (h o f), u a unit of r, maps   *)
(* the stable image of f into that of f' and the topologically nilpotent     *)
(* part of f into that of f' (any ideal j; no completeness).                 *)
(* ------------------------------------------------------------------------- *)

let MLCUT_PARTS_INTERTWINE = prove
 (`!r (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) j f f' h u.
        module r (G,e) /\ module r (G',e') /\ ring_ideal r j /\
        module_homomorphism r ((G,e),(G,e)) f /\
        module_homomorphism r ((G',e'),(G',e')) f' /\
        module_homomorphism r ((G,e),(G',e')) h /\
        ring_unit r u /\
        (!x. x IN group_carrier G ==> f'(h x) = e' u (h(f x)))
        ==> (!x. x IN module_stable_image G f
                 ==> h x IN module_stable_image G' f') /\
            (!x. x IN module_topnil_part r (G,e) j f
                 ==> h x IN module_topnil_part r (G',e') j f')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (h:B->C) x IN group_carrier G'`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r
       ((G:B group,e:A->B->B),(G':C group,e':A->C->C)) h` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MLCUT_ITER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "it") THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `f':C->C`]
    MLCUT_ITER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "it'") THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`]
    MLCUT_ENDO_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n y. y IN group_carrier G
          ==> ITER n (f':C->C) ((h:B->C) y) =
              e' (ring_pow r (u:A) n) (h (ITER n (f:B->B) y))`
  (LABEL_TAC "key") THENL
   [INDUCT_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[ITER_ALT; ring_pow] THENL
     [MODULE_ASM_SIMP_TAC[];
      SUBGOAL_THEN `(h:B->C) (ITER n (f:B->B) (f y)) IN group_carrier G'`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        USE_THEN "it" (fun th ->
          MATCH_MP_TAC(CONJUNCT1(SPEC `n:num` th))) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[RING_POW]]];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `x:B` THENL
   [REWRITE_TAC[module_stable_image; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    EXISTS_TAC `(e':A->C->C) (ring_pow r (ring_inv r u) n) ((h:B->C) y)` THEN
    SUBGOAL_THEN `ring_pow r (ring_inv r (u:A)) n IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_INV]; ALL_TAC] THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "it'" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC MLCUT_SMUL_INVERSE_POW THEN EXISTS_TAC `G':C group` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[module_topnil_part; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `k:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `n:num` o SPEC `k:num`) THEN
    EXISTS_TAC `n:num` THEN
    MATCH_MP_TAC MLCUT_IDEAL_POW_ENDO THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; RING_POW] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(G':C group,e':A->C->C)`; `j:A->bool`; `h:B->C`; `k:num`]
      MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Such a homomorphism carries the decomposition of G into that of G': it    *)
(* intertwines the two projections.                                          *)
(* ------------------------------------------------------------------------- *)

let MLCUT_INTERTWINE = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) (G':C group) (e':A->C->C)
    f f' h u.
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        module r (G',e') /\ finitely_generated_module r (G',e') /\
        module_homomorphism r ((G,e),(G,e)) f /\
        module_homomorphism r ((G',e'),(G',e')) f' /\
        module_homomorphism r ((G,e),(G',e')) h /\
        ring_unit r u /\
        (!x. x IN group_carrier G ==> f'(h x) = e' u (h(f x)))
        ==> !x. x IN group_carrier G
                ==> module_fitting_projection r (G',e') mo f' (h x) =
                    h(module_fitting_projection r (G,e) mo f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `mo:A->bool`; `f:B->B`; `f':C->C`; `h:B->C`;
                 `u:A`] MLCUT_PARTS_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (h:B->C) x IN group_carrier G') /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (h:B->C)(group_mul G x y) = group_mul G' (h x) (h y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r
       ((G:B group,e:A->B->B),(G':C group,e':A->C->C)) h` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                 `f:B->B`] MLCUT_FITTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "p" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G':C group`; `e':A->C->C`;
                 `f':C->C`] MLCUT_FITTING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c' = module_fitting_projection r (G':C group,e':A->C->C) mo f'` THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `f':C->C`]
    MODULE_BICOMMUTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM]) THEN
  DISCH_THEN(fun th -> let cj = CONJUNCTS th in
    MP_TAC(el 1 cj) THEN LABEL_TAC "s'" (el 4 cj) THEN
    LABEL_TAC "n'" (el 5 cj)) THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS o CONJUNCT1) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REMOVE_THEN "p" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `a = module_fitting_projection r (G:B group,e:A->B->B) mo f x` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(a:B) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:B) IN module_stable_image G f` THEN
    SIMP_TAC[module_stable_image; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `x:B`; `a:B`] MLCUT_GROUP_DIV_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL_LID]);;

(* ========================================================================= *)
(* Section 5. Bilinear forms: THE TWO-SIDED FORM. For a bilinear form bf on  *)
(* G with values in r and two endomorphisms fl, fr that are adjoint for it,  *)
(* bf (fl x) y = bf x (fr y): the stable image of fl is orthogonal on the    *)
(* left to the topologically nilpotent part of fr, the topologically         *)
(* nilpotent part of fl is orthogonal on the left to the stable image of fr, *)
(* the two projections are adjoint, and a form that is perfect on G (left    *)
(* nondegenerate and left representable) is perfect between the stable image *)
(* of fl and the stable image of fr. No symmetry of bf is used. The case     *)
(* fl = fr is that of an endomorphism that is self-adjoint on both sides.    *)
(* ========================================================================= *)

let MLCUT_FORM_FACTS = prove
 (`!r (G:B group) (e:A->B->B) (h:B->A).
        module_homomorphism r ((G,e),ring_module r) h
        ==> (!x. x IN group_carrier G ==> h x IN ring_carrier r) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> h(group_mul G x y) = ring_add r (h x) (h y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[]);;

let MLCUT_TWO_SIDED_ORTHOGONAL = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) fl fr (bf:B->B->A).
        maximal_ideal r mo /\ adically_complete r mo /\ module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) fl /\
        module_homomorphism r ((G,e),(G,e)) fr /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (fl x) y = bf x (fr y))
        ==> (!a z. a IN module_stable_image G fl /\
                   z IN module_topnil_part r (G,e) mo fr
                   ==> bf a z = ring_0 r) /\
            (!z a. z IN module_topnil_part r (G,e) mo fl /\
                   a IN module_stable_image G fr
                   ==> bf z a = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sep" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `fl:B->B`]
    MLCUT_ITER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "il" (GEN `n:num` (CONJUNCT1(SPEC_ALL th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `fr:B->B`]
    MLCUT_ENDO_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n x y. x IN group_carrier G /\ y IN group_carrier G
            ==> (bf:B->B->A) (ITER n fl x) y = bf x (ITER n fr y)`
  (LABEL_TAC "J") THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ITER]; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ITER] THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [ITER_ALT] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:B`; `z:B`] THEN
    REWRITE_TAC[module_stable_image; module_topnil_part; IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "sep" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(bf:B->B->A) a`]
        MLCUT_FORM_FACTS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `n:num` o SPEC `k:num`) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `a:B`)) THEN
    USE_THEN "J" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `ring_module (r:A ring)`; `mo:A->bool`;
                   `(bf:B->B->A) y`; `k:num`]
      MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_IDEAL_POW_RING_MODULE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `a:B`] THEN
  REWRITE_TAC[module_stable_image; module_topnil_part; IN_ELIM_THM] THEN
  STRIP_TAC THEN USE_THEN "sep" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(bf:B->B->A) z`]
      MLCUT_FORM_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `n:num` o SPEC `k:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `a:B`)) THEN
  REMOVE_THEN "J" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `ring_module (r:A ring)`; `mo:A->bool`;
                 `\x:B. (bf:B->B->A) x y`; `k:num`]
    MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_IDEAL_POW_RING_MODULE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MLCUT_TWO_SIDED = prove
 (`!(r:A ring) mo (G:B group) (e:A->B->B) fl fr (bf:B->B->A).
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) fl /\
        module_homomorphism r ((G,e),(G,e)) fr /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (bf x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism r ((G,e),ring_module r) (\x. bf x y)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> bf (fl x) y = bf x (fr y))
        ==> (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> bf (module_fitting_projection r (G,e) mo fl x) y =
                       bf x (module_fitting_projection r (G,e) mo fr y)) /\
            ((!x. x IN group_carrier G /\
                  (!y. y IN group_carrier G ==> bf x y = ring_0 r)
                  ==> x = group_id G)
             ==> !a. a IN module_stable_image G fl /\
                     (!y. y IN module_stable_image G fr
                          ==> bf a y = ring_0 r)
                     ==> a = group_id G) /\
            ((!h. module_homomorphism r ((G,e),ring_module r) h
                  ==> ?x. x IN group_carrier G /\
                          !y. y IN group_carrier G ==> bf x y = h y)
             ==> !h. module_homomorphism r ((G,e),ring_module r) h
                     ==> ?a. a IN module_stable_image G fl /\
                             !y. y IN module_stable_image G fr
                                 ==> bf a y = h y) /\
            ((!y. y IN group_carrier G /\
                  (!x. x IN group_carrier G ==> bf x y = ring_0 r)
                  ==> y = group_id G)
             ==> !y. y IN module_stable_image G fr /\
                     (!a. a IN module_stable_image G fl
                          ==> bf a y = ring_0 r)
                     ==> y = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                 `fl:B->B`; `fr:B->B`; `bf:B->B->A`]
    MLCUT_TWO_SIDED_ORTHOGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "oa") (LABEL_TAC "ob")) THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                 `fl:B->B`] MLCUT_FITTING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cl = module_fitting_projection r (G:B group,e:A->B->B) mo fl` THEN
  DISCH_THEN(fun th -> let cj = CONJUNCTS th in
    LABEL_TAC "l2" (el 1 cj) THEN LABEL_TAC "l3" (el 2 cj)) THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `G:B group`; `e:A->B->B`;
                 `fr:B->B`] MLCUT_FITTING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cr = module_fitting_projection r (G:B group,e:A->B->B) mo fr` THEN
  DISCH_THEN(fun th -> let cj = CONJUNCTS th in
    LABEL_TAC "r2" (el 1 cj) THEN LABEL_TAC "r3" (el 2 cj)) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (bf:B->B->A) (cl x) y = bf x (cr y)`
  (LABEL_TAC "adj") THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "l2" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "r2" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(cl:B->B) x IN group_carrier G /\ (cr:B->B) y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(cl:B->B) x IN module_stable_image G fl` THEN
      UNDISCH_TAC `(cr:B->B) y IN module_stable_image G fr` THEN
      SIMP_TAC[module_stable_image; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(bf:B->B->A) ((cl:B->B) x) ((cr:B->B) y)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:B group`; `y:B`; `(cr:B->B) y`]
        MLCUT_GROUP_DIV_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `(bf:B->B->A) ((cl:B->B) x)`] MLCUT_FORM_FACTS) THEN
      ASM_SIMP_TAC[GROUP_DIV; RING_ADD_LZERO];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`G:B group`; `x:B`; `(cl:B->B) x`]
        MLCUT_GROUP_DIV_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [SYM th]) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `\x:B. (bf:B->B->A) x ((cr:B->B) y)`]
        MLCUT_FORM_FACTS) THEN
      ASM_SIMP_TAC[GROUP_DIV; RING_ADD_LZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "nd") THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:B) IN module_stable_image G fl` THEN
      SIMP_TAC[module_stable_image; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "l3" (MP_TAC o SPEC `a:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "nd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "adj" (MP_TAC o SPECL [`a:B`; `y:B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "r2" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "rep") THEN X_GEN_TAC `h:B->A` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `h:B->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(cl:B->B) x0` THEN
    USE_THEN "l2" (MP_TAC o SPEC `x0:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:B) IN module_stable_image G fr` THEN
      SIMP_TAC[module_stable_image; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "r3" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "adj" (MP_TAC o SPECL [`x0:B`; `y:B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "rnd") THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:B) IN module_stable_image G fr` THEN
      SIMP_TAC[module_stable_image; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "r3" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "rnd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "adj" (MP_TAC o SPECL [`x:B`; `y:B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "l2" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_alg_saved_interface;;
type_invention_error := ml_aut_cut_alg_saved_tie;;
