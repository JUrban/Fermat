(* ========================================================================= *)
(* cbd_orb_twisted_compact.ml -- compactness of twisted conjugation on GL2   *)
(* of the adeles modulo the twisted centralizer (Langlands-Tunnell: cyclic   *)
(* base change for GL2 by a simple trace formula).                           *)
(*                                                                           *)
(* Main theorem ORB_TWISTED_COMPACT: for a cyclic extension l of k of prime  *)
(* degree with generator sg (infinite places of one of the two kinds of      *)
(* cbd_arch_kind), c elliptic over k, d in GL2(l) a norm representative of   *)
(* c, w a unit of the adeles of l and cs compact in GL2 of the adeles of l,  *)
(* there is a compact ds such that every x with x^-1 (w d) sg(x) in cs is    *)
(* t y with t in the twisted centralizer of w d and y in ds.                 *)
(*                                                                           *)
(* Route: the general theorem on closed twisted orbits of a locally compact  *)
(* second countable Hausdorff group (CBDALG_TWISTED_CONJ_COMPACT_PREIMAGE_   *)
(* CLOSED_ORBIT, FLT/cbd_bad_normclass.ml) applied once, to GL2 of the       *)
(* adeles of l. The twisted class of the principal adelic matrix of d is     *)
(* closed because it is a fibre of the continuous map e |-> (trace, det) of  *)
(* the twisted norm of e: THE ADELIC NORM THEOREM (ORBTC_ADELIC_NORM_FIBRE), *)
(* proved place by place and glued: nonsplit primes (the bad-place family),  *)
(* split primes (cyclic coordinates on the fibre ring), integral conjugators *)
(* at almost all primes (ORB_GOOD_TWISTED_LOCAL), the infinite adeles (the   *)
(* split kind by cyclic coordinates, C over R by the norm theorem of         *)
(* FLT/twistednorm.ml).                                                      *)
(*                                                                           *)
(* Part I: general lemmas. Part II: twisted conjugacy classes of GL2 of the  *)
(* adeles (prefix ORBTC_). The file uses theorems of FLT/splitfibre.ml and   *)
(* FLT/cbd_orb_good.ml.                                                      *)
(* ========================================================================= *)

let cbd_orb_twisted_compact_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/gl2conjcells.ml";;
type_invention_error := false;;
needs "FLT/archsplittheta.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_normclass.ml";;
(* PRIME_FIBRE_SPLIT_COMPLETELY, PRIME_FIBRE_GALOIS_CYCLE,                   *)
(* PRIME_FIBRE_SPLIT_SIGMA, COMPLETION_FIBRE_GL_PRODUCT.                     *)
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
(* ORB_GOOD_TWISTED_LOCAL, ORB_RATIONAL_GOOD_PRIMES and the lemmas           *)
(* ORBG_SIGMA_GL, ORBG_SEMILOCAL_COMPONENT_RATIONAL.                         *)
type_invention_error := false;;
needs "FLT/cbd_orb_good.ml";;
type_invention_error := true;;

let cbd_orb_twisted_compact_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part I. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Twisted conjugacy in a group with cyclic coordinates. Let s be an         *)
(* endomorphism of G and r 0, .., r m homomorphisms from G to H with r m =   *)
(* r 0 and r t (s x) = r (t + 1) x, such that x |-> (r t x), t < m, is a     *)
(* bijection from G onto the m-tuples of H (G is the product of m copies of  *)
(* H and s is the cyclic shift). Then r 0 (N x), N x = x s(x) .. s^(m-1)(x), *)
(* is the product r 0 x * r 1 x * .. * r (m-1) x, and two elements d, e of   *)
(* G are twisted conjugate, e = x^-1 d s(x), as soon as r 0 (N e) and        *)
(* r 0 (N d) are conjugate in H: with r 0 (N e) = z^-1 r 0 (N d) z take the  *)
(* x with r 0 x = z and r (t + 1) x = (r t d)^-1 (r t x) (r t e); the cycle  *)
(* closes because z r 0 (N e) = r 0 (N d) z. (The algebraic form of the      *)
(* statement that twisted conjugacy classes of an induced group are the      *)
(* conjugacy classes of the factor.)                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_TWISTED_CONJ_CYCLIC_COORDINATES =
  let lemma_step = prove
   (`!(H:B group) a b c u v.
        a IN group_carrier H /\ b IN group_carrier H /\
        c IN group_carrier H /\ u IN group_carrier H /\
        v IN group_carrier H
        ==> group_mul H (group_inv H u)
              (group_mul H
                 (group_mul H (group_inv H a) (group_mul H b c)) v) =
            group_mul H (group_inv H (group_mul H a u))
              (group_mul H b (group_mul H c v))`,
    REPEAT STRIP_TAC THEN GROUP_TAC)
  and lemma_close = prove
   (`!(H:B group) a z.
        a IN group_carrier H /\ z IN group_carrier H
        ==> group_mul H (group_inv H a)
              (group_mul H z
                 (group_mul H (group_inv H z) (group_mul H a z))) = z`,
    REPEAT STRIP_TAC THEN GROUP_TAC)
  and lemma_coord = prove
   (`!(H:B group) a b c.
        a IN group_carrier H /\ b IN group_carrier H /\
        c IN group_carrier H
        ==> group_mul H (group_inv H b)
              (group_mul H a
                 (group_mul H (group_inv H a) (group_mul H b c))) = c`,
    REPEAT STRIP_TAC THEN GROUP_TAC) in
  prove
   (`!(G:A group) (H:B group) (s:A->A) (r:num->A->B) m d e z.
        group_homomorphism (G,G) s /\
        (!t. t <= m ==> group_homomorphism (G,H) (r t)) /\
        (!x. x IN group_carrier G ==> r m x = r 0 x) /\
        (!t x. t < m /\ x IN group_carrier G ==> r t (s x) = r (SUC t) x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\
               (!t. t < m ==> r t x = r t y)
               ==> x = y) /\
        (!f. (!t. t < m ==> f t IN group_carrier H)
             ==> ?x. x IN group_carrier G /\ !t. t < m ==> r t x = f t) /\
        d IN group_carrier G /\ e IN group_carrier G /\
        z IN group_carrier H /\
        r 0 (sigma_norm_pow G s m e) =
        group_mul H (group_inv H z)
          (group_mul H (r 0 (sigma_norm_pow G s m d)) z)
        ==> ?x. x IN group_carrier G /\
                e = group_mul G (group_inv G x) (group_mul G d (s x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier G ==> (s:A->A) x IN group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t (x:A). t <= m /\ x IN group_carrier G
                ==> (r:num->A->B) t x IN group_carrier H`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC
       `!t. t <= m ==> group_homomorphism (G,H) ((r:num->A->B) t)` THEN
      DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i (x:A). x IN group_carrier G
                ==> sigma_norm_pow G (s:A->A) i x IN group_carrier G`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`z:B`;
      `\(y:B) (t:num). group_mul H (group_inv H ((r:num->A->B) t d))
                         (group_mul H y (r t (e:A)))`] num_RECURSION) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!t. t <= m ==> (f:num->B) t IN group_carrier H`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN
        ASSUME_TAC(MATCH_MP (ARITH_RULE `SUC t <= m ==> t <= m`) th)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i t. t + i <= m
            ==> (f:num->B) (t + i) =
                group_mul H
                  (group_inv H ((r:num->A->B) t (sigma_norm_pow G s i d)))
                  (group_mul H (f t) (r t (sigma_norm_pow G s i (e:A))))`
    (LABEL_TAC "B") THENL
     [INDUCT_TAC THENL
       [X_GEN_TAC `t:num` THEN
        DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES]) THEN
        REWRITE_TAC[ADD_CLAUSES; sigma_norm_pow] THEN
        SUBGOAL_THEN `(r:num->A->B) t (group_id G) = group_id H`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL;
                     GROUP_ID];
        ALL_TAC] THEN
      POP_ASSUM(LABEL_TAC "IH") THEN
      X_GEN_TAC `t:num` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
       `t + SUC i <= m
        ==> t < m /\ t <= m /\ SUC t <= m /\ SUC t + i <= m`)) THEN
      SUBGOAL_THEN `t + SUC i = SUC t + i` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      REMOVE_THEN "IH" (MP_TAC o SPEC `SUC t`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[sigma_norm_pow] THEN
      SUBGOAL_THEN
       `(r:num->A->B) t (group_mul G d (s (sigma_norm_pow G s i d))) =
        group_mul H (r t d) (r (SUC t) (sigma_norm_pow G s i d)) /\
        r t (group_mul G e (s (sigma_norm_pow G s i e))) =
        group_mul H (r t e) (r (SUC t) (sigma_norm_pow G s i e))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THEN
        (SUBGOAL_THEN `group_homomorphism (G,H) ((r:num->A->B) t)`
         MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
         DISCH_THEN(fun th ->
           ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]));
        ALL_TAC] THEN
      MATCH_MP_TAC lemma_step THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:num->B) m = z` ASSUME_TAC THENL
     [USE_THEN "B" (MP_TAC o SPECL [`m:num`; `0`]) THEN
      REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lemma_close THEN
      ASM_SIMP_TAC[LE_0];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!f. (!t. t < m ==> f t IN group_carrier H)
          ==> ?x:A. x IN group_carrier G /\
                    !t. t < m ==> (r:num->A->B) t x = f t` THEN
    DISCH_THEN(MP_TAC o SPEC `f:num->B`) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LT_IMP_LE]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!x y:A. x IN group_carrier G /\ y IN group_carrier G /\
              (!t. t < m ==> (r:num->A->B) t x = r t y)
              ==> x = y` THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    X_GEN_TAC `t:num` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(MATCH_MP (ARITH_RULE
       `t < m ==> t <= m /\ SUC t <= m /\ 0 < m`) th)) THEN
    SUBGOAL_THEN
     `(r:num->A->B) t (group_mul G (group_inv G x) (group_mul G d (s x))) =
      group_mul H (group_inv H (r t x)) (group_mul H (r t d) (r t (s x)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `group_homomorphism (G,H) ((r:num->A->B) t)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                     MATCH_MP GROUP_HOMOMORPHISM_INV th;
                     GROUP_MUL; GROUP_INV]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:num->A->B) t (s (x:A)) = f (SUC t)` SUBST1_TAC THENL
     [SUBGOAL_THEN `(r:num->A->B) t (s (x:A)) = r (SUC t) x`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `SUC t < m` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `SUC t = m` SUBST_ALL_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`~(SUC t < m)`; `SUC t <= m`] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:num->A->B) t (x:A) = f t` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC lemma_coord THEN ASM_SIMP_TAC[]);;


(* The same with the coordinates numbered in the other direction:            *)
(* r (t + 1) (s x) = r t x (the form in which the Galois twist permutes the  *)
(* primes above a split prime: sigma maps the component at q to the          *)
(* component at sigma(q)). It follows by the renumbering t |-> m - t.        *)

let GROUP_TWISTED_CONJ_CYCLIC_COORDINATES_REV = prove
 (`!(G:A group) (H:B group) (s:A->A) (r:num->A->B) m d e z.
        group_homomorphism (G,G) s /\
        (!t. t <= m ==> group_homomorphism (G,H) (r t)) /\
        (!x. x IN group_carrier G ==> r m x = r 0 x) /\
        (!t x. t < m /\ x IN group_carrier G ==> r (SUC t) (s x) = r t x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\
               (!t. t < m ==> r t x = r t y)
               ==> x = y) /\
        (!f. (!t. t < m ==> f t IN group_carrier H)
             ==> ?x. x IN group_carrier G /\ !t. t < m ==> r t x = f t) /\
        d IN group_carrier G /\ e IN group_carrier G /\
        z IN group_carrier H /\
        r 0 (sigma_norm_pow G s m e) =
        group_mul H (group_inv H z)
          (group_mul H (r 0 (sigma_norm_pow G s m d)) z)
        ==> ?x. x IN group_carrier G /\
                e = group_mul G (group_inv G x) (group_mul G d (s x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (LABEL_TAC "per") (CONJUNCTS_THEN2 (LABEL_TAC "shift")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "surj")
     STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> (s:A->A) x IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i (x:A). x IN group_carrier G
              ==> sigma_norm_pow G (s:A->A) i x IN group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `s:A->A`; `\t:num. (r:num->A->B) (m - t)`;
    `m:num`; `d:A`; `e:A`; `z:B`] GROUP_TWISTED_CONJ_CYCLIC_COORDINATES) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[SUB_REFL; SUB_0] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN USE_THEN "hom" MATCH_MP_TAC THEN
    ARITH_TAC;
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:num`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m - t = SUC(m - SUC t)` SUBST1_TAC THENL
     [UNDISCH_TAC `(t:num) < m` THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "shift" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(t:num) < m` THEN ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "H"))) THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `j = 0` THENL
     [UNDISCH_TAC `(j:num) < m` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "H" (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[SUB_0] THEN
      USE_THEN "per" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "H" (MP_TAC o SPEC `m - j:num`) THEN
      SUBGOAL_THEN `(m:num) - j < m /\ m - (m - j) = j`
       (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY UNDISCH_TAC [`~(j = 0)`; `(j:num) < m`] THEN ARITH_TAC];
    X_GEN_TAC `f:num->B` THEN DISCH_TAC THEN
    USE_THEN "surj" (MP_TAC o SPEC
     `\j. if j = 0 then (f:num->B) 0 else f (m - j)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THENL
       [UNDISCH_TAC `(j:num) < m` THEN ASM_REWRITE_TAC[];
        MAP_EVERY UNDISCH_TAC [`~(j = 0)`; `(j:num) < m`] THEN ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `t = 0` THENL
     [UNDISCH_TAC `(t:num) < m` THEN ASM_REWRITE_TAC[SUB_0] THEN
      DISCH_TAC THEN
      REMOVE_THEN "A" (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "A" (MP_TAC o SPEC `m - t:num`) THEN
      SUBGOAL_THEN `(m:num) - t < m /\ ~(m - t = 0) /\ m - (m - t) = t`
       (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY UNDISCH_TAC [`~(t = 0)`; `(t:num) < m`] THEN ARITH_TAC];
    USE_THEN "per" (fun th -> ASM_SIMP_TAC[th])]);;


(* ------------------------------------------------------------------------- *)
(* The case of a product of n + 1 copies with the cyclic shift: if           *)
(* x |-> (c 0 x, .., c n x) is an isomorphism of G onto the product of       *)
(* n + 1 copies of H and c j (s x) = c ((j + 1) MOD (n + 1)) x, then d and e *)
(* are twisted conjugate as soon as c 0 (N e) and c 0 (N d) are conjugate.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_TWISTED_CONJ_PRODUCT_SHIFT = prove
 (`!(G:A group) (H:B group) (s:A->A) (c:num->A->B) n d e z.
        group_homomorphism (G,G) s /\
        group_isomorphism (G,product_group (0..n) (\j. H))
                          (\x. RESTRICTION (0..n) (\j. c j x)) /\
        (!j. j <= n ==> group_homomorphism (G,H) (c j)) /\
        (!j x. j <= n /\ x IN group_carrier G
               ==> c j (s x) = c ((j + 1) MOD (n + 1)) x) /\
        d IN group_carrier G /\ e IN group_carrier G /\
        z IN group_carrier H /\
        c 0 (sigma_norm_pow G s (n + 1) e) =
        group_mul H (group_inv H z)
          (group_mul H (c 0 (sigma_norm_pow G s (n + 1) d)) z)
        ==> ?x. x IN group_carrier G /\
                e = group_mul G (group_inv G x) (group_mul G d (s x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "iso")
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "shift")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `!t. t < n + 1 ==> t MOD (n + 1) = t` (LABEL_TAC "modlt")
  THENL [SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. t MOD (n + 1) <= n` (LABEL_TAC "modle") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM LT_SUC_LE; ADD1; MOD_LT_EQ] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `s:A->A`;
    `\t:num. (c:num->A->B) (t MOD (n + 1))`; `n + 1`; `d:A`; `e:A`; `z:B`]
   GROUP_TWISTED_CONJ_CYCLIC_COORDINATES) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MOD_REFL] THEN
  SUBGOAL_THEN `0 MOD (n + 1) = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN USE_THEN "hom" MATCH_MP_TAC THEN
    USE_THEN "modle" MATCH_ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`t:num`; `x:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ADD1] THEN USE_THEN "shift" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `t < n + 1` THEN ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "H"))) THEN
    USE_THEN "iso" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
      REWRITE_RULE[GROUP_ISOMORPHISM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < n + 1` ASSUME_TAC THENL
     [UNDISCH_TAC `(j:num) <= n` THEN ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "H" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `f:num->B` THEN DISCH_THEN(LABEL_TAC "fH") THEN
    USE_THEN "iso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[GROUP_ISOMORPHISM]) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `RESTRICTION (0..n) (f:num->B)`) THEN
    REWRITE_TAC[IN_IMAGE; PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                IN_NUMSEG; LE_0] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "fH" MATCH_MP_TAC THEN
      UNDISCH_TAC `(j:num) <= n` THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `t < n + 1` THEN ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Twisted conjugacy is transported along an isomorphism of groups that      *)
(* intertwines the twists.                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_TWISTED_CONJ_ISOMORPHIC_IMAGE = prove
 (`!(G:A group) (H:B group) (f:A->B) (fi:B->A) (s:A->A) (s':B->B) d e y.
        group_isomorphisms (G,H) (f,fi) /\
        (!x. x IN group_carrier G
             ==> s x IN group_carrier G /\ f(s x) = s'(f x)) /\
        d IN group_carrier G /\ e IN group_carrier G /\
        y IN group_carrier H /\
        f e = group_mul H (group_inv H y) (group_mul H (f d) (s' y))
        ==> ?x. x IN group_carrier G /\
                e = group_mul G (group_inv G x) (group_mul G d (s x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> rand(concl th) = `fi:B->A`)) THEN
  EXISTS_TAC `(fi:B->A) y` THEN
  SUBGOAL_THEN `(fi:B->A) y IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A) ((fi:B->A) y) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:A->B) (group_mul G (group_inv G ((fi:B->A) y))
                (group_mul G d (s (fi y)))) =
    f e`
  MP_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,H) (f:A->B)` THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th;
                   GROUP_MUL; GROUP_INV]);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `fi:B->A`) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Inverse ring isomorphisms give inverse isomorphisms of GL_N (the group    *)
(* part of CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP of                      *)
(* FLT/cbd_real_adelic.ml, without the topologies).                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_ISOMORPHISMS_RING_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (fi:B->A).
     ring_homomorphism (r,r') f /\ ring_homomorphism (r',r) fi /\
     (!x. x IN ring_carrier r ==> fi(f x) = x) /\
     (!y. y IN ring_carrier r' ==> f(fi y) = y)
     ==> group_isomorphisms
           (general_linear_group r:(A^N^N)group,general_linear_group r')
           (ring_matrix_map f,ring_matrix_map fi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[group_isomorphisms] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  FIRST [EXISTS_TAC `r:A ring`; EXISTS_TAC `r':B ring`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The complex numbers as a Galois extension of the real numbers: the        *)
(* extension (real_ring,complex_ring) Cx is finite of degree 2 and Galois,   *)
(* and complex conjugation generates its Galois group. (1 and i span, so the *)
(* degree is at most 2; the identity and cnj are two automorphisms over the  *)
(* reals, so the Galois group has at least 2 elements; and its cardinality   *)
(* is at most the degree.)                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_SPANNING_REAL_COMPLEX = prove
 (`ring_spanning (real_ring,complex_ring) Cx {Cx(&1),ii}`,
  REWRITE_TAC[RING_SPANNING_ALT; COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
  REWRITE_TAC[SUBSET; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
  SUBST1_TAC(SPEC `z:complex` COMPLEX_EXPAND) THEN
  SUBGOAL_THEN
   `Cx(Re z) + ii * Cx(Im z) =
    ring_add complex_ring
      (ring_mul complex_ring (Cx(Re z)) (Cx(&1)))
      (ring_mul complex_ring (Cx(Im z)) ii)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN
  REWRITE_TAC[REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC RING_SPAN_INC THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_INSERT]);;

let FINITE_EXTENSION_REAL_COMPLEX = prove
 (`finite_extension (real_ring,complex_ring) Cx`,
  REWRITE_TAC[FINITE_EXTENSION_SPANNING; field_extension; FIELD_REAL_RING;
              FIELD_COMPLEX_RING; RING_MONOMORPHISM_CX] THEN
  EXISTS_TAC `{Cx(&1),ii}` THEN
  REWRITE_TAC[RING_SPANNING_REAL_COMPLEX; FINITE_INSERT; FINITE_EMPTY]);;

let CNJ_IN_GALOIS_GROUP_REAL_COMPLEX = prove
 (`cnj IN group_carrier(galois_group (real_ring,complex_ring) Cx)`,
  REWRITE_TAC[IN_GALOIS_GROUP; RING_AUTOMORPHISM_CNJ; CNJ_CX] THEN
  REWRITE_TAC[permutes; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[CNJ_CNJ; CNJ_INJ]);;

let EXTENSION_DEGREE_REAL_COMPLEX = prove
 (`extension_degree (real_ring,complex_ring) Cx = 2 /\
   galois_extension (real_ring,complex_ring) Cx`,
  MP_TAC(ISPECL [`Cx`; `real_ring`; `complex_ring`] CARD_GALOIS_GROUP_LE) THEN
  REWRITE_TAC[FINITE_EXTENSION_REAL_COMPLEX] THEN STRIP_TAC THEN
  SUBGOAL_THEN `extension_degree (real_ring,complex_ring) Cx <= 2`
  ASSUME_TAC THENL
   [MP_TAC(INST [`{Cx(&1),ii}`,`b:complex->bool`]
     (ISPECL [`Cx`; `real_ring`; `complex_ring`]
        RING_SPANNING_CONTAINS_BASIS)) THEN
    REWRITE_TAC[FIELD_REAL_RING; RING_HOMOMORPHISM_CX;
                RING_SPANNING_REAL_COMPLEX] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(c:complex->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{Cx(&1),ii}` THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Cx`; `real_ring`; `complex_ring`; `c:complex->bool`]
      EXTENSION_DEGREE_EQ_CARD_BASIS) THEN
    ASM_REWRITE_TAC[FIELD_REAL_RING; RING_HOMOMORPHISM_CX] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC LE_TRANS `CARD {Cx(&1),ii}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; NOT_IN_EMPTY] THEN
      COND_CASES_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 <= CARD(group_carrier(galois_group (real_ring,complex_ring) Cx))`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `CARD {(I:complex->complex),cnj}` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `~(I:complex->complex = cnj)` ASSUME_TAC THENL
       [DISCH_THEN(MP_TAC o AP_TERM `Im` o C AP_THM `ii`) THEN
        REWRITE_TAC[I_THM; CNJ_II; IM_NEG; IM_II] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; NOT_IN_EMPTY;
                   IN_INSERT] THEN
      ARITH_TAC;
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
      REWRITE_TAC[CNJ_IN_GALOIS_GROUP_REAL_COMPLEX] THEN
      REWRITE_TAC[IN_GALOIS_GROUP; PERMUTES_I; RING_AUTOMORPHISM_I; I_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (real_ring,complex_ring) Cx = 2 /\
    CARD(group_carrier(galois_group (real_ring,complex_ring) Cx)) = 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`CARD(group_carrier(galois_group (real_ring,complex_ring) Cx)) <=
       extension_degree (real_ring,complex_ring) Cx`;
      `extension_degree (real_ring,complex_ring) Cx <= 2`;
      `2 <= CARD(group_carrier(galois_group (real_ring,complex_ring) Cx))`]
    THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Cx`; `real_ring`; `complex_ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  REWRITE_TAC[FINITE_EXTENSION_REAL_COMPLEX] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let GALOIS_GROUP_REAL_COMPLEX_GENERATED = prove
 (`subgroup_generated (galois_group (real_ring,complex_ring) Cx) {cnj} =
   galois_group (real_ring,complex_ring) Cx`,
  MATCH_MP_TAC CYCLIC_PRIME_ORDER_GROUP THEN
  SIMP_TAC[FINITE_GALOIS_GROUP; FINITE_EXTENSION_REAL_COMPLEX;
           CNJ_IN_GALOIS_GROUP_REAL_COMPLEX] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPECL [`Cx`; `real_ring`; `complex_ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    REWRITE_TAC[FINITE_EXTENSION_REAL_COMPLEX;
                EXTENSION_DEGREE_REAL_COMPLEX] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PRIME_2];
    REWRITE_TAC[GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Im` o C AP_THM `ii`) THEN
    REWRITE_TAC[I_THM; CNJ_II; IM_NEG; IM_II] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Choice with finitely many exceptions: if R p y is solvable for every p in *)
(* P, and solvable with y in U p for all but finitely many p, then there is  *)
(* a choice function f with f p in U p for all but finitely many p.          *)
(* ------------------------------------------------------------------------- *)

let EXISTS_CHOICE_FINITE_EXCEPTIONS = prove
 (`!(P:K->bool) (R:K->B->bool) (U:K->B->bool).
        (!p. p IN P ==> ?y. R p y) /\
        FINITE {p | p IN P /\ ~(?y. R p y /\ y IN U p)}
        ==> ?f. (!p. p IN P ==> R p (f p)) /\
                FINITE {p | p IN P /\ ~(f p IN U p)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?f:K->B. !p. p IN P
                 ==> R p (f p) /\
                     ((?y. R p y /\ y IN U p) ==> f p IN U p)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `p:K` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `?y:B. R (p:K) y /\ y IN U p` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A local-global principle for twisted conjugacy. Let G be a group with a   *)
(* map s and with homomorphisms pr p into groups H p (p in P) that are       *)
(* compatible with maps t p of the H p, jointly injective, and such that     *)
(* every family (f p) with f p in a given set U p for all but finitely many  *)
(* p is the family of components of an element of G (G is a restricted       *)
(* product). If e is locally twisted conjugate to d at every p, with a       *)
(* conjugator in U p for all but finitely many p, then e = x^-1 d s(x) in G. *)
(* ------------------------------------------------------------------------- *)

let GROUP_TWISTED_CONJ_LOCAL_GLOBAL = prove
 (`!(G:A group) (s:A->A) (P:K->bool) (H:K->B group) (pr:K->A->B)
    (t:K->B->B) (U:K->B->bool) (d:A) (e:A).
        (!p. p IN P ==> group_homomorphism (G,H p) (pr p)) /\
        (!x. x IN group_carrier G ==> s x IN group_carrier G) /\
        (!p x. p IN P /\ x IN group_carrier G
               ==> pr p (s x) = t p (pr p x)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\
               (!p. p IN P ==> pr p x = pr p y)
               ==> x = y) /\
        (!f. (!p. p IN P ==> f p IN group_carrier (H p)) /\
             FINITE {p | p IN P /\ ~(f p IN U p)}
             ==> ?x. x IN group_carrier G /\ !p. p IN P ==> pr p x = f p) /\
        d IN group_carrier G /\ e IN group_carrier G /\
        (!p. p IN P
             ==> ?y. y IN group_carrier (H p) /\
                     pr p e = group_mul (H p) (group_inv (H p) y)
                                (group_mul (H p) (pr p d) (t p y))) /\
        FINITE {p | p IN P /\
                    ~(?y. (y IN group_carrier (H p) /\
                           pr p e = group_mul (H p) (group_inv (H p) y)
                                      (group_mul (H p) (pr p d) (t p y))) /\
                          y IN U p)}
        ==> ?x. x IN group_carrier G /\
                e = group_mul G (group_inv G x) (group_mul G d (s x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2
   (LABEL_TAC "sc") (CONJUNCTS_THEN2 (LABEL_TAC "tw") (CONJUNCTS_THEN2
   (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "glue")
     STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`P:K->bool`;
    `\(p:K) (y:B). y IN group_carrier (H p) /\
                   (pr:K->A->B) p e =
                   group_mul (H p) (group_inv (H p) y)
                     (group_mul (H p) (pr p d) ((t:K->B->B) p y))`;
    `U:K->B->bool`] EXISTS_CHOICE_FINITE_EXCEPTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->B` STRIP_ASSUME_TAC) THEN
  USE_THEN "glue" (MP_TAC o SPEC `f:K->B`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  X_GEN_TAC `p:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (G,(H:K->B group) p) ((pr:K->A->B) p)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_INV th;
                 GROUP_MUL; GROUP_INV]));;


(* ------------------------------------------------------------------------- *)
(* Iterates of a ring automorphism.                                          *)
(* ------------------------------------------------------------------------- *)

let RING_AUTOMORPHISM_ITER = prove
 (`!(r:A ring) (f:A->A) n.
        ring_automorphism r f ==> ring_automorphism r (ITER n f)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `ITER 0 (f:A->A) = I` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER; I_THM];
      REWRITE_TAC[RING_AUTOMORPHISM_I]];
    SUBGOAL_THEN `ITER (SUC n) (f:A->A) = f o ITER n f` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM];
      MATCH_MP_TAC RING_AUTOMORPHISM_COMPOSE THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Scalar matrices of units are central elements of GL_N.                    *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_SCALAR_CENTRAL = prove
 (`!(r:A ring) (w:A).
        ring_unit r w
        ==> (ring_matrix_scalar r w:A^N^N) IN
            group_carrier(general_linear_group r) /\
            !u:A^N^N.
               u IN group_carrier(general_linear_group r)
               ==> group_mul (general_linear_group r)
                     (ring_matrix_scalar r w) u =
                   group_mul (general_linear_group r)
                     u (ring_matrix_scalar r w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MATRIX_GENERAL_LINEAR_GROUP]);;

(* ========================================================================= *)
(* Part II. Twisted conjugacy classes of GL2 of the adeles.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over a field of characteristic not 2 an elliptic matrix is regular        *)
(* semisimple: if the discriminant vanished, half the trace would be a       *)
(* double root. (The statement GL2_ELLIPTIC_REGULAR_SEMISIMPLE, with its     *)
(* proof, in the notions gl2_elliptic_cell and gl2_regular_semisimple.)      *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ELLIPTIC_REGULAR = prove
 (`!(k:A ring) (c:A^2^2).
     field k /\ ~(ring_char k = 2) /\ c IN gl2_elliptic_cell k
     ==> gl2_regular_semisimple k c`,
  REWRITE_TAC[gl2_elliptic_cell; IN_ELIM_THM; gl2_regular_semisimple] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_DET) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
  SPEC_TAC(`ring_matrix_det k (c:A^2^2)`,`d:A`) THEN
  SPEC_TAC(`ring_matrix_trace k (c:A^2^2)`,`t:A`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_pow k t 2) (ring_mul k (ring_of_num k 4) d):A
    IN ring_carrier k`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
  (* 2 is invertible; with w = 1 / 2 both roots would be t w *)
  SUBGOAL_THEN `ring_unit k (ring_of_num k 2:A)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    DISCH_TAC THEN MP_TAC PRIME_2 THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_char(k:A ring)` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_CHAR_EQ_1; TRIVIAL_RING_10] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul k t w:A`; `ring_mul k t w:A`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [MP_TAC(RING_RULE
     `ring_mul k (ring_of_num k 2) w = ring_1 k
      ==> t = ring_add k (ring_mul k t w) (ring_mul k t w):A`) THEN
    ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS
     `ring_mul k (ring_mul k (ring_of_num k 4) d) (ring_mul k w w):A` THEN
    CONJ_TAC THENL
     [MP_TAC(RING_RULE
       `ring_mul k (ring_of_num k 2) w = ring_1 k
        ==> d = ring_mul k (ring_mul k (ring_of_num k 4) d)
                           (ring_mul k w w):A`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(RING_RULE
       `ring_sub k (ring_pow k t 2) (ring_mul k (ring_of_num k 4) d) =
        ring_0 k
        ==> ring_mul k (ring_mul k (ring_of_num k 4) d) (ring_mul k w w) =
            ring_mul k (ring_mul k t w) (ring_mul k t w):A`) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The components of GL2 of the finite adeles of l at the primes of k: the   *)
(* restriction semilocal_eval (k,l) h p of a finite adele of l to the primes *)
(* above p is a ring homomorphism into the fibre ring, compatible with the   *)
(* Galois twist (finite_adele_transport above, sigma_tensor below).          *)
(* (RING_HOMOMORPHISM_SEMILOCAL_EVAL is a local lemma of                     *)
(* FLT/twistedcutshift.ml.)                                                  *)
(* ------------------------------------------------------------------------- *)

let ORBTC_SEMILOCAL_EVAL_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> ring_homomorphism
          (finite_adele_ring(ring_of_integers l),completion_fibre (k,l) h p)
          (semilocal_eval (k,l) h p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE;
              RING_HOMOMORPHISM_COMPONENTWISE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; semilocal_eval;
                RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x (q:B->bool)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[finite_adele_ring] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
     `\P:B->bool. fraction_ring
                   (adic_completion_ring (ring_of_integers (l:B ring)) P)`
     RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS];
    ASM_REWRITE_TAC[semilocal_eval; RESTRICTION]]);;

let ORBTC_SEMILOCAL_EVAL_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> semilocal_eval (k,l) h p
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg x) =
         sigma_tensor (k,l) h p sg (semilocal_eval (k,l) h p x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[semilocal_eval; sigma_tensor; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                 `q:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[finite_adele_transport] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let ORBTC_SEMILOCAL_COMPONENT_SIGMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> semilocal_component (k,l) h p
           (ring_matrix_map
              (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg) x) =
         sigma_gl (k,l) h p sg (semilocal_component (k,l) h p x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[semilocal_component; sigma_gl] THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTC_SEMILOCAL_EVAL_TRANSPORT THEN
  ASM_REWRITE_TAC[]);;

(* The component maps as homomorphisms of GL2.                               *)

let ORBTC_SEMILOCAL_COMPONENT_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> group_homomorphism
          (general_linear_group(finite_adele_ring(ring_of_integers l)):
           (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group,
           general_linear_group(completion_fibre (k,l) h p))
          (semilocal_component (k,l) h p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `semilocal_component (k:A ring,l:B ring) h p =
    (ring_matrix_map (semilocal_eval (k,l) h p):
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; semilocal_component]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  MATCH_MP_TAC ORBTC_SEMILOCAL_EVAL_HOM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime of k below a prime of l in the fibre of p is p (a clause of     *)
(* NUMBER_FIELD_ADIC_COMPLETION_EXTENSION, FLT/adele_basechange.ml).         *)
(* ------------------------------------------------------------------------- *)

let ORBTC_PRIME_FIBRE_CONTRACTION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) (q:B->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     q IN prime_fibre (k,l) h p
     ==> {x | x IN ring_carrier(ring_of_integers k) /\ h x IN q} = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gluing of finite adeles of l from their restrictions to the fibres: a     *)
(* family (af p) of elements of the fibre rings at the primes p of k,        *)
(* integral for all but finitely many p, is the family of restrictions of    *)
(* one finite adele of l (its value at q is af (the prime below q) q).       *)
(* ------------------------------------------------------------------------- *)

let ORBTC_FINITE_ADELE_GLUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (af:(A->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> af p IN ring_carrier(completion_fibre (k,l) h p)) /\
     FINITE {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 ~(af p IN semilocal_integers (k,l) h p)}
     ==> RESTRICTION
           {q | prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})}
           (\q. af {x | x IN ring_carrier(ring_of_integers k) /\ h x IN q} q)
         IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
         !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> semilocal_eval (k,l) h p
                  (RESTRICTION
                    {q | prime_ideal (ring_of_integers l) q /\
                         ~(q = {ring_0 l})}
                    (\q. af {x | x IN ring_carrier(ring_of_integers k) /\
                                 h x IN q} q)) = af p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "acar")
     (LABEL_TAC "fin"))))) THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 (l:B ring)})
        ==> prime_ideal (ring_of_integers k)
              {x | x IN ring_carrier(ring_of_integers k) /\
                   (h:A->B) x IN q} /\
            ~({x | x IN ring_carrier(ring_of_integers k) /\ h x IN q} =
              {ring_0 (k:A ring)}) /\
            q IN prime_fibre (k,l) h
                  {x | x IN ring_carrier(ring_of_integers k) /\ h x IN q}`
  (LABEL_TAC "ctr") THENL
   [X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "ctr" (MP_TAC o SPEC `q:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "acar" (MP_TAC o SPEC
       `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN q}`) THEN
      ASM_REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                      IN_CARTESIAN_PRODUCT] THEN
      DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\p. prime_fibre (k:A ring,l:B ring) (h:A->B) p)
        {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             ~((af:(A->bool)->(B->bool)->
                   (num->B->bool)#(num->B->bool)->bool) p IN
               semilocal_integers (k,l) h p)})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE] THEN
    X_GEN_TAC `q:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN q}`) THEN
    REMOVE_THEN "ctr" (MP_TAC o SPEC `q:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[semilocal_integers; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
             SUBRING_ADIC_COMPLETION_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[semilocal_eval] THEN
  REMOVE_THEN "acar" (MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:B->bool` THEN
  REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    ORBTC_PRIME_FIBRE_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* A finite adele of l is determined by its restrictions to the fibres, and  *)
(* a matrix over the finite adeles by its components.                        *)
(* ------------------------------------------------------------------------- *)

let ORBTC_SEMILOCAL_EVAL_INJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) u v.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
     v IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> semilocal_eval (k,l) h p u = semilocal_eval (k,l) h p v)
     ==> u = v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "u")
     (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "eq")))))) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:B->bool` THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers l) (q:B->bool) /\
    ~(q = {ring_0 (l:B ring)})`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC
     `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN q}`) THEN
    ASM_REWRITE_TAC[semilocal_eval] THEN
    DISCH_THEN(MP_TAC o C AP_THM `q:B->bool`) THEN
    REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h
        {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN q}`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    REMOVE_THEN "u" (MP_TAC o hd o CONJUNCTS o REWRITE_RULE
     [FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
      RING_OF_INTEGERS]) THEN
    REMOVE_THEN "v" (MP_TAC o hd o CONJUNCTS o REWRITE_RULE
     [FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
      RING_OF_INTEGERS]) THEN
    ASM_MESON_TAC[]]);;

let ORBTC_SEMILOCAL_COMPONENT_INJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) y.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     ring_matrix (finite_adele_ring(ring_of_integers l)) x /\
     ring_matrix (finite_adele_ring(ring_of_integers l)) y /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> semilocal_component (k,l) h p x =
              semilocal_component (k,l) h p y)
     ==> x = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC ORBTC_SEMILOCAL_EVAL_INJ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ring_matrix]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ring_matrix]; ALL_TAC] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[semilocal_component; CART_EQ] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* The components of a finite adele, and of an element of GL2 of the finite  *)
(* adeles, are integral at all but finitely many primes of k.                *)
(* ------------------------------------------------------------------------- *)

let ORBTC_SEMILOCAL_EVAL_INTEGRAL_FINITE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) z.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     z IN ring_carrier(finite_adele_ring(ring_of_integers l))
     ==> FINITE {p | prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                     ~(semilocal_eval (k,l) h p z IN
                       semilocal_integers (k,l) h p)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ISPEC
   `\q:B->bool. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                     (h:A->B) x IN q}` FINITE_IMAGE)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[semilocal_eval; semilocal_integers;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
           SUBRING_ADIC_COMPLETION_INTEGERS] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:B->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    ORBTC_PRIME_FIBRE_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM IN_IMAGE; ETA_AX]);;

let ORBTC_SEMILOCAL_COMPONENT_INTEGRAL_FINITE =
  let lemma = prove
   (`!(k:A ring) (l:B ring) (h:A->B)
      (m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       ring_matrix (finite_adele_ring(ring_of_integers l)) m
       ==> FINITE {p | prime_ideal (ring_of_integers k) p /\
                       ~(p = {ring_0 k}) /\
                       ~(semilocal_component (k,l) h p m IN
                         integral_matrix_set
                          (semilocal_integers (k,l) h p))}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FINITE {p | prime_ideal (ring_of_integers k) p /\
                            ~(p = {ring_0 (k:A ring)}) /\
                            ~(semilocal_eval (k,l) (h:A->B) p
                               ((m:((B->bool)->(num->B->bool)#
                                    (num->B->bool)->bool)^2^2)$i$j) IN
                              semilocal_integers (k,l) h p)}`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ORBTC_SEMILOCAL_EVAL_INTEGRAL_FINITE THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ring_matrix (finite_adele_ring(ring_of_integers l))
         (m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
           ~(semilocal_eval (k,l) (h:A->B) p
              ((m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)$1$1)
             IN semilocal_integers (k,l) h p)} UNION
      {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           ~(semilocal_eval (k,l) h p (m$1$2) IN
             semilocal_integers (k,l) h p)} UNION
      {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           ~(semilocal_eval (k,l) h p (m$2$1) IN
             semilocal_integers (k,l) h p)} UNION
      {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           ~(semilocal_eval (k,l) h p (m$2$2) IN
             semilocal_integers (k,l) h p)}` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; integral_matrix_set;
                semilocal_component; FORALL_1_2_2] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    MESON_TAC[]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B)
      (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       x IN group_carrier
             (general_linear_group(finite_adele_ring(ring_of_integers l)))
       ==> FINITE {p | prime_ideal (ring_of_integers k) p /\
                       ~(p = {ring_0 k}) /\
                       ~(semilocal_component (k,l) h p x IN
                         semilocal_integral_set (k,l) h p)}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
           ~(semilocal_component (k,l) (h:A->B) p
              (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
             integral_matrix_set (semilocal_integers (k,l) h p))} UNION
      {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           ~(semilocal_component (k,l) h p
              (ring_matrix_inv (finite_adele_ring(ring_of_integers l)) x) IN
             integral_matrix_set (semilocal_integers (k,l) h p))}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
      ASM_REWRITE_TAC[RING_MATRIX_INV];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[semilocal_integral_set; integral_units_set; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBTC_SEMILOCAL_COMPONENT_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC
       `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
       (CONJUNCT1 th)) THEN
      MP_TAC(SPEC
       `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
       (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]);;

(* ------------------------------------------------------------------------- *)
(* Gluing of GL2 of the finite adeles of l: a family of elements of GL2 of   *)
(* the fibre rings at the primes of k, in the integral sets at all but       *)
(* finitely many primes, is the family of components of one element of GL2   *)
(* of the finite adeles of l. (The matrix and the matrix of the inverses are *)
(* glued entry by entry; their product has the components of 1.)             *)
(* ------------------------------------------------------------------------- *)

let ORBTC_GL_GLUE =
  let mg = prove
   (`!(k:A ring) (l:B ring) (h:A->B)
      (m:(A->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
            ==> ring_matrix (completion_fibre (k,l) h p) (m p)) /\
       FINITE {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                   ~(m p IN integral_matrix_set
                              (semilocal_integers (k,l) h p))}
       ==> ?x. ring_matrix (finite_adele_ring(ring_of_integers l)) x /\
               !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> semilocal_component (k,l) h p x = m p`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> RESTRICTION
                  {q | prime_ideal (ring_of_integers l) q /\
                       ~(q = {ring_0 (l:B ring)})}
                  (\q. (((m:(A->bool)->((B->bool)->(num->B->bool)#
                            (num->B->bool)->bool)^2^2)
                         {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                              (h:A->B) x IN q})$i$j) q)
                IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
                !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                    ==> semilocal_eval (k,l) h p
                         (RESTRICTION
                           {q | prime_ideal (ring_of_integers l) q /\
                                ~(q = {ring_0 l})}
                           (\q. ((m {x | x IN ring_carrier
                                               (ring_of_integers k) /\
                                         h x IN q})$i$j) q)) =
                        (m p)$i$j`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`;
        `\p:A->bool. ((m:(A->bool)->((B->bool)->(num->B->bool)#
                         (num->B->bool)->bool)^2^2) p)$i$j`]
       ORBTC_FINITE_ADELE_GLUE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
         (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; integral_matrix_set] THEN
        X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `(lambda i j.
         RESTRICTION
           {q | prime_ideal (ring_of_integers l) q /\
                ~(q = {ring_0 (l:B ring)})}
           (\q. (((m:(A->bool)->((B->bool)->(num->B->bool)#
                     (num->B->bool)->bool)^2^2)
                  {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                       (h:A->B) x IN q})$i$j) q)):
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2];
      ALL_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[semilocal_component; CART_EQ; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA; DIMINDEX_2]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B)
      (f:(A->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
            ==> f p IN group_carrier
                        (general_linear_group(completion_fibre (k,l) h p))) /\
       FINITE {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                   ~(f p IN semilocal_integral_set (k,l) h p)}
       ==> ?x. x IN group_carrier
                     (general_linear_group
                       (finite_adele_ring(ring_of_integers l))) /\
               !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> semilocal_component (k,l) h p x = f p`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gl")
       (LABEL_TAC "fin"))))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `f:(A->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
     mg) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `\p:A->bool. ring_matrix_inv (completion_fibre (k:A ring,l:B ring)
                                      (h:A->B) p)
                    ((f:(A->bool)->((B->bool)->(num->B->bool)#
                         (num->B->bool)->bool)^2^2) p)`] mg) THEN
    ASM_REWRITE_TAC[RING_MATRIX_INV] THEN
    ANTS_TAC THENL
     [USE_THEN "fin" (MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; semilocal_integral_set;
                  integral_units_set;
                  CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
     STRIP_ASSUME_TAC) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        REMOVE_THEN "gl" (MP_TAC o SPEC `p:A->bool`) THEN
        ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
        USE_THEN "fin" (MATCH_MP_TAC o MATCH_MP
         (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; semilocal_integral_set;
                    integral_units_set] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (finite_adele_ring(ring_of_integers l))
        (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) y =
      ring_matrix_1 (finite_adele_ring(ring_of_integers (l:B ring)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ORBTC_SEMILOCAL_COMPONENT_INJ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[RING_MATRIX_MUL; RING_MATRIX_1] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBTC_SEMILOCAL_EVAL_HOM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`finite_adele_ring(ring_of_integers (l:B ring))`;
        `completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
        `semilocal_eval (k:A ring,l:B ring) (h:A->B) p`;
        `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
        `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
       RING_MATRIX_MAP_MUL) THEN
      MP_TAC(ISPECL
       [`finite_adele_ring(ring_of_integers (l:B ring))`;
        `completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
        `semilocal_eval (k:A ring,l:B ring) (h:A->B) p`]
       (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_1)) THEN
      ASM_REWRITE_TAC[GSYM semilocal_component] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MUL_RINV THEN
      REMOVE_THEN "gl" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
    EXISTS_TAC
     `ring_matrix_det (finite_adele_ring(ring_of_integers (l:B ring)))
       (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)` THEN
    REWRITE_TAC[RING_MATRIX_DET] THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers (l:B ring))`;
      `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
      `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
     RING_MATRIX_DET_MUL) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
    DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The standing facts of a cyclic extension of number fields of prime degree *)
(* with a generator sg, and the twist of GL2 of a fibre ring.                *)
(* ------------------------------------------------------------------------- *)

let ORBTC_CYCLIC_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h
     ==> field k /\ field l /\ finite_extension(k,l) h /\
         ring_automorphism l sg /\ ring_char k = 0 /\
         ~(sg = group_id(galois_group(k,l) h)) /\
         ring_homomorphism(l,l) sg /\ ring_isomorphism(l,l) sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(k,l) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism l (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `number_field (k:A ring)` THEN SIMP_TAC[number_field];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
                   `{group_id(galois_group(k,l) (h:A->B))}`]
      TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; trivial_group] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[CARD_SING] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_MESON_TAC[PRIME_1];
    ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_MESON_TAC[ring_automorphism]]);;

let ORBTC_SIGMA_GL_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> group_homomorphism
          (general_linear_group(completion_fibre (k,l) h p),
           general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) /\
         (!y. y IN group_carrier
                    (general_linear_group(completion_fibre (k,l) h p))
              ==> sigma_gl (k,l) h p sg y IN
                  group_carrier
                    (general_linear_group(completion_fibre (k,l) h p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `sigma_gl (k:A ring,l:B ring) (h:A->B) p sg =
      (ring_matrix_map (sigma_tensor (k,l) h p sg):
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; sigma_gl]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC SIGMA_TENSOR_RING_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local norm theorem at a prime p of k with ONE prime of l above it     *)
(* (inert or ramified): in GL2 of the fibre ring, two elements whose twisted *)
(* norms have the same trace and determinant are twisted conjugate when the  *)
(* norm is regular semisimple. (TWISTED_NORM_REGULAR_SIGMA_CONJ of the       *)
(* bad-place family at the pair of LOCAL_CYCLIC_PAIR_COMPLETION_FIBRE; the   *)
(* automorphism of that pair is sigma_tensor on the fibre ring, so its       *)
(* matrix map is sigma_gl on GL2 of the fibre ring.)                         *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_NORM_FIBRE_NONSPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool) (w:B->bool)
    (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) e.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     prime_fibre (k,l) h p = {w} /\
     d IN group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
     e IN group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
     gl2_regular_semisimple (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d) /\
     ring_matrix_trace (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) e) =
     ring_matrix_trace (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d) /\
     ring_matrix_det (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) e) =
     ring_matrix_det (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d)
     ==> ?x. x IN group_carrier
                   (general_linear_group(completion_fibre (k,l) h p)) /\
             e = group_mul (general_linear_group(completion_fibre (k,l) h p))
                   (group_inv
                     (general_linear_group(completion_fibre (k,l) h p)) x)
                   (group_mul
                     (general_linear_group(completion_fibre (k,l) h p)) d
                     (sigma_gl (k,l) h p sg x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    ORBTC_SIGMA_GL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `w:B->bool`;
                 `sg:B->B`] LOCAL_CYCLIC_PAIR_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `fk:((num->A->bool)#(num->A->bool)->bool)->real`
   (X_CHOOSE_THEN
     `fl:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->real`
     (ASSUME_TAC o CONJUNCT1))) THEN
  ABBREV_TAC
   `s' = \x:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
           if x IN ring_carrier(completion_fibre (k:A ring,l:B ring)
                                  (h:A->B) p)
           then sigma_tensor (k,l) h p sg x else x` THEN
  SUBGOAL_THEN
   `!m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
        m IN group_carrier
              (general_linear_group
                (completion_fibre (k:A ring,l:B ring) (h:A->B) p))
        ==> ring_matrix_map s' m = sigma_gl (k,l) h p sg m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[sigma_gl] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN
    EXISTS_TAC `completion_fibre (k:A ring,l:B ring) (h:A->B) p` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP];
      EXPAND_TAC "s'" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
        m IN group_carrier
              (general_linear_group
                (completion_fibre (k:A ring,l:B ring) (h:A->B) p))
        ==> sigma_norm_pow
              (general_linear_group(completion_fibre (k,l) h p))
              (ring_matrix_map s') (extension_degree(k,l) h) m =
            sigma_norm_pow
              (general_linear_group(completion_fibre (k,l) h p))
              (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDLOC_SIGMA_NORM_POW_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `fk:((num->A->bool)#(num->A->bool)->bool)->real`;
    `completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
    `fl:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->real`;
    `completion_fibre_hom (k:A ring,l:B ring) (h:A->B) p`;
    `s':((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
    `extension_degree(k:A ring,l:B ring) (h:A->B)`;
    `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   TWISTED_NORM_REGULAR_SIGMA_CONJ) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[is_sigma_conj] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN ASM_SIMP_TAC[GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The completion of a number field at a nonzero prime is a field.           *)
(* ------------------------------------------------------------------------- *)

let ORBTC_FIELD_COMPLETION = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k})
     ==> field(fraction_ring(adic_completion_ring (ring_of_integers k) p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  SIMP_TAC[field_of_fractions]);;

(* ------------------------------------------------------------------------- *)
(* The local norm theorem at a prime p of k that splits completely in l.     *)
(* The fibre ring is the product of the completions of l at the primes       *)
(* q t = sg^t(w0), t < n, above p (PRIME_FIBRE_GALOIS_CYCLE), each of them   *)
(* isomorphic to K_p by iso (q t) (PRIME_FIBRE_SPLIT_COMPLETELY), and in     *)
(* the coordinates r t x = iso (q t) (x at q t) the twist is the shift       *)
(* r (t + 1) (sigma x) = r t x (PRIME_FIBRE_SPLIT_SIGMA); x |-> (r t x) is a *)
(* bijection onto the n-tuples of GL2(K_p) (COMPLETION_FIBRE_GL_PRODUCT).    *)
(* Then GROUP_TWISTED_CONJ_CYCLIC_COORDINATES_REV, with the conjugacy of     *)
(* r 0 (N e) and r 0 (N d) in GL2 of the field K_p (equal trace and          *)
(* determinant, regular: CBDALG_GL2_REGULAR_CONJUGATE_TRACE_DET).            *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_NORM_FIBRE_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) e.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h p = {w}) /\
     d IN group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
     e IN group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
     gl2_regular_semisimple (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d) /\
     ring_matrix_trace (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) e) =
     ring_matrix_trace (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d) /\
     ring_matrix_det (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) e) =
     ring_matrix_det (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d)
     ==> ?x. x IN group_carrier
                   (general_linear_group(completion_fibre (k,l) h p)) /\
             e = group_mul (general_linear_group(completion_fibre (k,l) h p))
                   (group_inv
                     (general_linear_group(completion_fibre (k,l) h p)) x)
                   (group_mul
                     (general_linear_group(completion_fibre (k,l) h p)) d
                     (sigma_gl (k,l) h p sg x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th)))
              [0;1;2;3;4;5;6;7;8;9;10;11] THEN
    MP_TAC(el 12 (CONJUNCTS th)) THEN
    MP_TAC(el 13 (CONJUNCTS th)) THEN
    MP_TAC(el 14 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    ORBTC_SIGMA_GL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `n = extension_degree (k:A ring,l:B ring) (h:A->B)` THEN
  DISCH_THEN(LABEL_TAC "det") THEN DISCH_THEN(LABEL_TAC "tr") THEN
  DISCH_THEN(LABEL_TAC "reg") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    PRIME_FIBRE_SPLIT_COMPLETELY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN
     `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
          ((num->A->bool)#(num->A->bool)->bool)`
     (LABEL_TAC "iso")))) THEN
  SUBGOAL_THEN
   `?w0:B->bool. w0 IN prime_fibre (k:A ring,l:B ring) (h:A->B) p`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
    UNDISCH_TAC `prime_fibre (k:A ring,l:B ring) (h:A->B) p HAS_SIZE n` THEN
    ASM_REWRITE_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_EMPTY] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                 `w0:B->bool`] PRIME_FIBRE_GALOIS_CYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "stab") (LABEL_TAC "cyc")) THEN
  SUBGOAL_THEN
   `!t. IMAGE (ITER t (sg:B->B)) (w0:B->bool) IN
        prime_fibre (k:A ring,l:B ring) (h:A->B) p`
  (LABEL_TAC "Q") THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I];
      REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN
      USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ITER n (sg:B->B)) (w0:B->bool) = IMAGE (ITER 0 sg) w0`
  (LABEL_TAC "per") THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`]
      GALOIS_GROUP_ITER_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ITER_POINTLESS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t t'. t < n /\ t' < n /\
           IMAGE (ITER t (sg:B->B)) (w0:B->bool) = IMAGE (ITER t' sg) w0
           ==> t = t'`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "cyc" (MP_TAC o SPEC
     `IMAGE (ITER t (sg:B->B)) (w0:B->bool)`) THEN
    ANTS_TAC THENL [USE_THEN "Q" MATCH_ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:num`; `t':num`] o CONJUNCT2) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `r = \(t:num) (m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
          (ring_matrix_map
            ((iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
                  ((num->A->bool)#(num->A->bool)->bool))
             (IMAGE (ITER t (sg:B->B)) (w0:B->bool)))
            (ring_matrix_map
              (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
                  y (IMAGE (ITER t sg) w0)) m):
           ((num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
  SUBGOAL_THEN
   `!t. ring_homomorphism
         (completion_fibre (k:A ring,l:B ring) (h:A->B) p,
          fraction_ring(adic_completion_ring (ring_of_integers l)
                         (IMAGE (ITER t (sg:B->B)) (w0:B->bool))))
         (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
             y (IMAGE (ITER t sg) w0))`
  (LABEL_TAC "evhom") THENL
   [GEN_TAC THEN REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
     `\P:B->bool. fraction_ring
                   (adic_completion_ring (ring_of_integers (l:B ring)) P)`
     RING_HOMOMORPHISM_PRODUCT_PROJECTION)) THEN
    USE_THEN "Q" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ring_isomorphism
         (fraction_ring(adic_completion_ring (ring_of_integers l)
                         (IMAGE (ITER t (sg:B->B)) (w0:B->bool))),
          fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         ((iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
               ((num->A->bool)#(num->A->bool)->bool))
          (IMAGE (ITER t sg) w0))`
  (LABEL_TAC "isoQ") THENL
   [GEN_TAC THEN
    USE_THEN "iso" (MP_TAC o SPEC
     `IMAGE (ITER t (sg:B->B)) (w0:B->bool)`) THEN
    USE_THEN "Q" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t <= n
        ==> group_homomorphism
             (general_linear_group
               (completion_fibre (k:A ring,l:B ring) (h:A->B) p),
              general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             ((r:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
                 ((num->A->bool)#(num->A->bool)->bool)^2^2) t)`
  (LABEL_TAC "rhom") THENL
   [X_GEN_TAC `t:num` THEN DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "r" THEN
    SUBGOAL_THEN
     `(\m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
          (ring_matrix_map
            ((iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
                  ((num->A->bool)#(num->A->bool)->bool))
             (IMAGE (ITER t (sg:B->B)) (w0:B->bool)))
            (ring_matrix_map
              (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
                  y (IMAGE (ITER t sg) w0)) m):
           ((num->A->bool)#(num->A->bool)->bool)^2^2)) =
      ring_matrix_map (iso (IMAGE (ITER t sg) w0)) o
      ring_matrix_map
       (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
           y (IMAGE (ITER t sg) w0))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
          (IMAGE (ITER t (sg:B->B)) (w0:B->bool)))):
      (((num->B->bool)#(num->B->bool)->bool)^2^2)group` THEN
    CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THENL
     [USE_THEN "evhom" MATCH_ACCEPT_TAC;
      MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      USE_THEN "isoQ" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier
              (general_linear_group
                (completion_fibre (k:A ring,l:B ring) (h:A->B) p))
        ==> (r:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
               ((num->A->bool)#(num->A->bool)->bool)^2^2) n x = r 0 x`
  (LABEL_TAC "rper") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "r" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t < n /\
          x IN group_carrier
                (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) (h:A->B) p))
          ==> (r:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
                 ((num->A->bool)#(num->A->bool)->bool)^2^2) (SUC t)
                (sigma_gl (k,l) h p sg x) = r t x`
  (LABEL_TAC "rshift") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "r" THEN
    REWRITE_TAC[sigma_gl; ITER_POINTLESS; IMAGE_o] THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
      `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
           ((num->A->bool)#(num->A->bool)->bool)`;
      `IMAGE (ITER t (sg:B->B)) (w0:B->bool)`;
      `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)$i$j`]
     PRIME_FIBRE_SPLIT_SIGMA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
      group_carrier
       (general_linear_group
         (completion_fibre (k:A ring,l:B ring) (h:A->B) p))` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier
                (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) (h:A->B) p)) /\
          y IN group_carrier
                (general_linear_group (completion_fibre (k,l) h p)) /\
          (!t. t < n
               ==> (r:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
                      ->((num->A->bool)#(num->A->bool)->bool)^2^2) t x =
                   r t y)
          ==> x = y`
  (LABEL_TAC "rinj") THENL
   [MAP_EVERY X_GEN_TAC
     [`u:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
      `v:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "H"))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      COMPLETION_FIBRE_GL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "cyc" (MP_TAC o SPEC `q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    REMOVE_THEN "H" (MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "r" THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                       (IMAGE (ITER t (sg:B->B)) (w0:B->bool)))`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `(iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
            ((num->A->bool)#(num->A->bool)->bool))
       (IMAGE (ITER t (sg:B->B)) (w0:B->bool))`]
     RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
      USE_THEN "isoQ" MATCH_ACCEPT_TAC;
      MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `completion_fibre (k:A ring,l:B ring) (h:A->B) p` THEN
      CONJ_TAC THENL
       [USE_THEN "evhom" MATCH_ACCEPT_TAC;
        ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]];
      MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `completion_fibre (k:A ring,l:B ring) (h:A->B) p` THEN
      CONJ_TAC THENL
       [USE_THEN "evhom" MATCH_ACCEPT_TAC;
        ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. (!t. t < n
             ==> f t IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers (k:A ring))
                          p))))
        ==> ?x. x IN group_carrier
                      (general_linear_group
                        (completion_fibre (k,l:B ring) (h:A->B) p)) /\
                !t. t < n
                    ==> (r:num->((B->bool)->(num->B->bool)#(num->B->bool)->
                            bool)^2^2->
                           ((num->A->bool)#(num->A->bool)->bool)^2^2) t x =
                        f t`
  (LABEL_TAC "rsurj") THENL
   [X_GEN_TAC `f:num->((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    DISCH_THEN(LABEL_TAC "fH") THEN
    SUBGOAL_THEN
     `?ivq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)->
           ((num->B->bool)#(num->B->bool)->bool).
        !q. q IN prime_fibre (k:A ring,l:B ring) (h:A->B) p
            ==> ring_homomorphism
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) q))
                 (ivq q) /\
                !a. a IN ring_carrier
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) p))
                    ==> (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                             ->((num->A->bool)#(num->A->bool)->bool)) q
                          (ivq q a) = a`
    (X_CHOOSE_THEN
      `ivq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)->
           ((num->B->bool)#(num->B->bool)->bool)` (LABEL_TAC "inv")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `q:B->bool` THEN
      REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
      REMOVE_THEN "iso" (MP_TAC o SPEC `q:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      COMPLETION_FIBRE_GL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC
     `RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) p)
       (\q. ring_matrix_map
             ((ivq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)->
                   ((num->B->bool)#(num->B->bool)->bool)) q)
             ((f:num->((num->A->bool)#(num->A->bool)->bool)^2^2)
              (@t. t < n /\ q = IMAGE (ITER t (sg:B->B)) (w0:B->bool))))`) THEN
    REWRITE_TAC[IN_IMAGE; PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(@t. t < n /\ q = IMAGE (ITER t (sg:B->B)) (w0:B->bool)) < n`
      ASSUME_TAC THENL
       [REMOVE_THEN "cyc" (MP_TAC o SPEC `q:B->bool`) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT1) THEN SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
        `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)`;
        `(ivq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)->
              ((num->B->bool)#(num->B->bool)->bool)) q`]
       (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ANTS_TAC THENL
       [USE_THEN "inv" (MP_TAC o SPEC `q:B->bool`) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      USE_THEN "fH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "gx") ASSUME_TAC)) THEN
    EXISTS_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(@t'. t' < n /\
            IMAGE (ITER t (sg:B->B)) (w0:B->bool) = IMAGE (ITER t' sg) w0) =
      t`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `t':num` THEN
      REWRITE_TAC[] THEN EQ_TAC THENL
       [STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "gx" (MP_TAC o C AP_THM
     `IMAGE (ITER t (sg:B->B)) (w0:B->bool)`) THEN
    REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "Q" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXPAND_TAC "r" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_map (\a:(num->A->bool)#(num->A->bool)->bool. a)
       ((f:num->((num->A->bool)#(num->A->bool)->bool)^2^2) t)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RING_MATRIX_MAP_ID]] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)` THEN
    CONJ_TAC THENL
     [REMOVE_THEN "fH" (MP_TAC o SPEC `t:num`) THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
      REWRITE_TAC[] THEN
      USE_THEN "inv" (MP_TAC o SPEC
       `IMAGE (ITER t (sg:B->B)) (w0:B->bool)`) THEN
      USE_THEN "Q" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow
      (general_linear_group(completion_fibre (k:A ring,l:B ring) (h:A->B) p))
      (sigma_gl (k,l) h p sg) n d IN
    group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
    sigma_norm_pow
      (general_linear_group(completion_fibre (k,l) h p))
      (sigma_gl (k,l) h p sg) n e IN
    group_carrier(general_linear_group(completion_fibre (k,l) h p))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (completion_fibre (k:A ring,l:B ring) (h:A->B) p)
     (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
        (sigma_gl (k,l) h p sg) n d) /\
    ring_matrix (completion_fibre (k,l) h p)
     (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
        (sigma_gl (k,l) h p sg) n e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (completion_fibre (k:A ring,l:B ring) (h:A->B) p,
      fraction_ring(adic_completion_ring (ring_of_integers k) p))
     (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
         (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
              ((num->A->bool)#(num->A->bool)->bool))
         (IMAGE (ITER 0 (sg:B->B)) (w0:B->bool))
         (y (IMAGE (ITER 0 sg) w0)))`
  (LABEL_TAC "chom") THENL
   [SUBGOAL_THEN
     `(\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
         (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
              ((num->A->bool)#(num->A->bool)->bool))
         (IMAGE (ITER 0 (sg:B->B)) (w0:B->bool))
         (y (IMAGE (ITER 0 sg) w0))) =
      iso (IMAGE (ITER 0 sg) w0) o
      (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
          y (IMAGE (ITER 0 sg) w0))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        (IMAGE (ITER 0 (sg:B->B)) (w0:B->bool)))` THEN
    CONJ_TAC THENL
     [USE_THEN "evhom" MATCH_ACCEPT_TAC;
      MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      USE_THEN "isoQ" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
      ring_matrix (completion_fibre (k:A ring,l:B ring) (h:A->B) p) m
      ==> (r:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
             ((num->A->bool)#(num->A->bool)->bool)^2^2) 0 m =
          ring_matrix_map
           (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
               (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
                    ((num->A->bool)#(num->A->bool)->bool))
               (IMAGE (ITER 0 (sg:B->B)) (w0:B->bool))
               (y (IMAGE (ITER 0 sg) w0))) m`
  (LABEL_TAC "r0") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "r" THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `completion_fibre (k:A ring,l:B ring) (h:A->B) p` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN group_carrier
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers (k:A ring)) p))) /\
        (r:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
           ((num->A->bool)#(num->A->bool)->bool)^2^2) 0
          (sigma_norm_pow
            (general_linear_group(completion_fibre (k,l:B ring) (h:A->B) p))
            (sigma_gl (k,l) h p sg) n e) =
        group_mul
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
         (group_inv
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))) z)
         (group_mul
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (r 0
             (sigma_norm_pow
               (general_linear_group(completion_fibre (k,l) h p))
               (sigma_gl (k,l) h p sg) n d)) z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC CBDALG_GL2_REGULAR_CONJUGATE_TRACE_DET THEN
    USE_THEN "rhom" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LE_0; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[ORBTC_FIELD_COMPLETION] THEN
    MP_TAC(ISPECL
     [`completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
         (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
              ((num->A->bool)#(num->A->bool)->bool))
         (IMAGE (ITER 0 (sg:B->B)) (w0:B->bool))
         (y (IMAGE (ITER 0 sg) w0))`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_TRACE_MAP)) THEN
    MP_TAC(ISPECL
     [`completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
         (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)->
              ((num->A->bool)#(num->A->bool)->bool))
         (IMAGE (ITER 0 (sg:B->B)) (w0:B->bool))
         (y (IMAGE (ITER 0 sg) w0))`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_DET_MAP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
    EXISTS_TAC `completion_fibre (k:A ring,l:B ring) (h:A->B) p` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(completion_fibre (k:A ring,l:B ring) (h:A->B) p):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `sigma_gl (k:A ring,l:B ring) (h:A->B) p sg`;
    `r:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
       ((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `n:num`;
    `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `z:((num->A->bool)#(num->A->bool)->bool)^2^2`]
   GROUP_TWISTED_CONJ_CYCLIC_COORDINATES_REV) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The components of rational matrices: the component at p of the finite     *)
(* part of the principal adelic matrix of m in GL2(l) is the image of m      *)
(* under completion_fibre_map (k,l) h p (ORBG_SEMILOCAL_COMPONENT_RATIONAL   *)
(* of FLT/cbd_orb_good.ml), and this map commutes with sg.                   *)
(* ------------------------------------------------------------------------- *)

let ORBTC_FIBRE_MAP_SIGMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool) a.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     a IN ring_carrier l
     ==> completion_fibre_map (k,l) h p (sg a) =
         sigma_tensor (k,l) h p sg (completion_fibre_map (k,l) h p a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_isomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    SIMP_TAC[IN_GALOIS_GROUP; ring_automorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x:B. completion_fibre_map (k:A ring,l:B ring) (h:A->B) p x =
          semilocal_eval (k,l) h p
            (finite_adele_map (ring_of_integers l,l) I x)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[completion_fibre_map; semilocal_eval; prime_fibre];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                 `finite_adele_map (ring_of_integers (l:B ring),l) I (a:B)`]
    ORBTC_SEMILOCAL_EVAL_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FINITE_ADELE_TRANSPORT_MAP THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_ISOMORPHISM_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FRACTION_FIELD; I_THM]);;

let ORBTC_FIBRE_MAP_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> group_homomorphism
          (general_linear_group l:(B^2^2)group,
           general_linear_group(completion_fibre (k,l) h p))
          (ring_matrix_map (completion_fibre_map (k,l) h p)) /\
         (!m:B^2^2.
            m IN group_carrier(general_linear_group l)
            ==> ring_matrix_map (completion_fibre_map (k,l) h p)
                  (ring_matrix_map sg m) =
                sigma_gl (k,l) h p sg
                  (ring_matrix_map (completion_fibre_map (k,l) h p) m)) /\
         (!j (m:B^2^2).
            m IN group_carrier(general_linear_group l)
            ==> ring_matrix_map (completion_fibre_map (k,l) h p)
                  (sigma_norm_pow (general_linear_group l)
                     (ring_matrix_map sg) j m) =
                sigma_norm_pow
                  (general_linear_group(completion_fibre (k,l) h p))
                  (sigma_gl (k,l) h p sg) j
                  (ring_matrix_map (completion_fibre_map (k,l) h p) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group l:(B^2^2)group,
      general_linear_group(completion_fibre (k,l) h p))
     (ring_matrix_map (completion_fibre_map (k:A ring,l:B ring) (h:A->B) p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:B^2^2.
      m IN group_carrier(general_linear_group l)
      ==> ring_matrix_map (completion_fibre_map (k:A ring,l:B ring) (h:A->B) p)
            (ring_matrix_map sg m) =
          sigma_gl (k,l) h p sg
            (ring_matrix_map (completion_fibre_map (k,l) h p) m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[sigma_gl] THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTC_FIBRE_MAP_SIGMA THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(m:B^2^2) IN group_carrier(general_linear_group l)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conjugator may be changed by an element of the twisted centralizer:   *)
(* if a d s1^-1 = d then (a b)^-1 d (s1 s2) = b^-1 d s2.                     *)
(* ------------------------------------------------------------------------- *)

let ORBTC_TWISTED_CENTRALIZER_ABSORB = prove
 (`!(G:A group) a b d s1 s2.
        a IN group_carrier G /\ b IN group_carrier G /\
        d IN group_carrier G /\ s1 IN group_carrier G /\
        s2 IN group_carrier G /\
        group_mul G (group_mul G a d) (group_inv G s1) = d
        ==> group_mul G (group_inv G (group_mul G a b))
              (group_mul G d (group_mul G s1 s2)) =
            group_mul G (group_inv G b) (group_mul G d s2)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The local component at p of a rational matrix of k, pushed into the fibre *)
(* ring, is the component of its image in GL2(l).                            *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_AT_RATIONAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) (c:A^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     c IN group_carrier(general_linear_group k)
     ==> ring_matrix_map (completion_fibre_hom (k,l) h p)
           (local_at k p (ring_matrix_map (adele_map k) c)) =
         ring_matrix_map (completion_fibre_map (k,l) h p)
           (ring_matrix_map h c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SIMP_TAC[CART_EQ; local_at; ring_matrix_map; LAMBDA_BETA] THEN
  REWRITE_TAC[adele_map; SND] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The Galois element sg acts on GL2(l).                                     *)

let ORBTC_SG_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     sg IN group_carrier(galois_group(k,l) h)
     ==> ring_homomorphism (l,l) sg /\
         group_homomorphism
          (general_linear_group l:(B^2^2)group,general_linear_group l)
          (ring_matrix_map sg) /\
         (!m:B^2^2. m IN group_carrier(general_linear_group l)
                    ==> ring_matrix_map sg m IN
                        group_carrier(general_linear_group l))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm relation h c = y^-1 N(d) y in GL2(l) gives the local norm        *)
(* relation in GL2 of the fibre ring at every prime p of k.                  *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_NORM_RELATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (c:A^2^2) (d:B^2^2) (y:B^2^2) j.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     c IN group_carrier(general_linear_group k) /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) j d)
          y)
     ==> ring_matrix_map (completion_fibre_hom (k,l) h p)
           (local_at k p (ring_matrix_map (adele_map k) c)) =
         group_mul (general_linear_group(completion_fibre (k,l) h p))
           (group_inv (general_linear_group(completion_fibre (k,l) h p))
              (ring_matrix_map (completion_fibre_map (k,l) h p) y))
           (group_mul (general_linear_group(completion_fibre (k,l) h p))
              (sigma_norm_pow
                 (general_linear_group(completion_fibre (k,l) h p))
                 (sigma_gl (k,l) h p sg) j
                 (ring_matrix_map (completion_fibre_map (k,l) h p) d))
              (ring_matrix_map (completion_fibre_map (k,l) h p) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `c:A^2^2`]
    ORBTC_LOCAL_AT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_SG_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    ORBTC_FIBRE_MAP_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) j
      (d:B^2^2) IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_INV th;
                 GROUP_MUL; GROUP_INV]));;

(* The integral set of a fibre ring lies in GL2 of the fibre ring.           *)

let ORBTC_SEMILOCAL_INTEGRAL_SET_SUBSET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) z.
     z IN semilocal_integral_set (k,l) h p
     ==> z IN group_carrier(general_linear_group(completion_fibre (k,l) h p))`,
  REWRITE_TAC[semilocal_integral_set; integral_units_set; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a prime p of k that is good for c, d, y (the five conditions of        *)
(* ORB_RATIONAL_GOOD_PRIMES), a twisted conjugate x^-1 d_p sigma(x) of the   *)
(* component d_p of d that lies in the integral set has a conjugator in the  *)
(* integral set (ORB_GOOD_TWISTED_LOCAL: x = t z with t in the twisted       *)
(* centralizer and z integral; then z does it).                              *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_NORM_FIBRE_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    (p:A->bool) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     c IN group_carrier(general_linear_group k) /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree(k,l) h) d) y) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     (!q. q IN prime_fibre (k,l) h p
          ==> ramification_index (ring_of_integers k,ring_of_integers l) h q =
              1) /\
     local_at k p (ring_matrix_map (adele_map k) c) IN
     local_integral_set k p /\
     ring_matrix_scalar
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) p))
          (ring_matrix_trace
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (local_at k p (ring_matrix_map (adele_map k) c))) 2)
        (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers k) p))
          (ring_of_num
            (fraction_ring(adic_completion_ring (ring_of_integers k) p)) 4)
          (ring_matrix_det
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (local_at k p (ring_matrix_map (adele_map k) c))))) IN
     local_integral_set k p /\
     semilocal_component (k,l) h p
      (lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j)) IN
     semilocal_integral_set (k,l) h p /\
     semilocal_component (k,l) h p
      (lambda i j. SND((ring_matrix_map (adele_map l) y)$i$j)) IN
     semilocal_integral_set (k,l) h p /\
     x IN group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
     group_mul (general_linear_group(completion_fibre (k,l) h p))
       (group_inv (general_linear_group(completion_fibre (k,l) h p)) x)
       (group_mul (general_linear_group(completion_fibre (k,l) h p))
          (ring_matrix_map (completion_fibre_map (k,l) h p) d)
          (sigma_gl (k,l) h p sg x)) IN
     semilocal_integral_set (k,l) h p
     ==> ?z. z IN semilocal_integral_set (k,l) h p /\
             group_mul (general_linear_group(completion_fibre (k,l) h p))
               (group_inv (general_linear_group(completion_fibre (k,l) h p)) x)
               (group_mul (general_linear_group(completion_fibre (k,l) h p))
                  (ring_matrix_map (completion_fibre_map (k,l) h p) d)
                  (sigma_gl (k,l) h p sg x)) =
             group_mul (general_linear_group(completion_fibre (k,l) h p))
               (group_inv (general_linear_group(completion_fibre (k,l) h p)) z)
               (group_mul (general_linear_group(completion_fibre (k,l) h p))
                  (ring_matrix_map (completion_fibre_map (k,l) h p) d)
                  (sigma_gl (k,l) h p sg z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ORBG_SEMILOCAL_COMPONENT_RATIONAL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`; `c:A^2^2`;
    `d:B^2^2`; `y:B^2^2`; `extension_degree(k:A ring,l:B ring) (h:A->B)`]
   ORBTC_LOCAL_NORM_RELATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
    `local_at k p (ring_matrix_map (adele_map (k:A ring)) (c:A^2^2))`;
    `ring_matrix_map (completion_fibre_map (k:A ring,l:B ring) (h:A->B) p)
       (d:B^2^2)`;
    `ring_matrix_map (completion_fibre_map (k:A ring,l:B ring) (h:A->B) p)
       (y:B^2^2)`;
    `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   ORB_GOOD_TWISTED_LOCAL) THEN
  REWRITE_TAC[GSYM ORBG_SIGMA_GL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
   (X_CHOOSE_THEN
     `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
     STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    ORBTC_SIGMA_GL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
    group_carrier
     (general_linear_group
       (completion_fibre (k:A ring,l:B ring) (h:A->B) p)) /\
    ring_matrix_map (completion_fibre_map (k,l) h p) (d:B^2^2) IN
    group_carrier(general_linear_group(completion_fibre (k,l) h p))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ORBTC_SEMILOCAL_INTEGRAL_SET_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_gl (k:A ring,l:B ring) (h:A->B) p sg
      (group_mul (general_linear_group(completion_fibre (k,l) h p)) t z) =
    group_mul (general_linear_group(completion_fibre (k,l) h p))
      (sigma_gl (k,l) h p sg t) (sigma_gl (k,l) h p sg z)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ORBTC_TWISTED_CENTRALIZER_ABSORB THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If h c = y^-1 m y in GL2(l) with c elliptic over k, then m is regular     *)
(* semisimple (m is the twisted norm of a norm representative of c).         *)
(* ------------------------------------------------------------------------- *)

let ORBTC_NORM_REGULAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:A^2^2) (m:B^2^2) (y:B^2^2).
     field k /\ ~(ring_char k = 2) /\ ring_homomorphism(k,l) h /\
     c IN gl2_elliptic_cell k /\
     m IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l) m y)
     ==> gl2_regular_semisimple l m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTC_ELLIPTIC_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN gl2_elliptic_cell k` THEN
    REWRITE_TAC[gl2_elliptic_cell; IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[gl2_regular_semisimple] THEN
  MP_TAC(ISPECL [`l:B ring`; `m:B^2^2`; `y:B^2^2`]
    CBDALG_GL_CONJUGATE_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local norm theorem at every prime p of k: in GL2 of the fibre ring,   *)
(* e with trace and determinant of the twisted norm equal to those of d is   *)
(* twisted conjugate to d, when the norm of d is regular semisimple.         *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_NORM_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) e.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     d IN group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
     e IN group_carrier(general_linear_group(completion_fibre (k,l) h p)) /\
     gl2_regular_semisimple (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d) /\
     ring_matrix_trace (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) e) =
     ring_matrix_trace (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d) /\
     ring_matrix_det (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) e) =
     ring_matrix_det (completion_fibre (k,l) h p)
       (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
          (sigma_gl (k,l) h p sg) (extension_degree(k,l) h) d)
     ==> ?x. x IN group_carrier
                   (general_linear_group(completion_fibre (k,l) h p)) /\
             e = group_mul (general_linear_group(completion_fibre (k,l) h p))
                   (group_inv
                     (general_linear_group(completion_fibre (k,l) h p)) x)
                   (group_mul
                     (general_linear_group(completion_fibre (k,l) h p)) d
                     (sigma_gl (k,l) h p sg x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) (h:A->B) p = {w}`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    MATCH_MP_TAC ORBTC_LOCAL_NORM_FIBRE_NONSPLIT THEN
    EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBTC_LOCAL_NORM_FIBRE_SPLIT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois twist of GL2 of the finite adeles of l.                        *)
(* ------------------------------------------------------------------------- *)

let ORBTC_FINITE_TRANSPORT_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field l /\ sg IN group_carrier(galois_group(k,l) h)
     ==> ring_homomorphism
          (finite_adele_ring(ring_of_integers l),
           finite_adele_ring(ring_of_integers l))
          (finite_adele_transport (ring_of_integers l,ring_of_integers l)
             sg) /\
         group_homomorphism
          (general_linear_group(finite_adele_ring(ring_of_integers l)):
           (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group,
           general_linear_group(finite_adele_ring(ring_of_integers l)))
          (ring_matrix_map
            (finite_adele_transport (ring_of_integers l,ring_of_integers l)
               sg)) /\
         (!x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
            x IN group_carrier
                  (general_linear_group
                    (finite_adele_ring(ring_of_integers l)))
            ==> ring_matrix_map
                 (finite_adele_transport
                   (ring_of_integers l,ring_of_integers l) sg) x IN
                group_carrier
                  (general_linear_group
                    (finite_adele_ring(ring_of_integers l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (finite_adele_ring(ring_of_integers l),
      finite_adele_ring(ring_of_integers l))
     (finite_adele_transport (ring_of_integers (l:B ring),ring_of_integers l)
        (sg:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Components of twisted norms, traces and determinants.                     *)
(* ------------------------------------------------------------------------- *)

let ORBTC_COMPONENT_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) j.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     x IN group_carrier
           (general_linear_group(finite_adele_ring(ring_of_integers l)))
     ==> semilocal_component (k,l) h p
           (sigma_norm_pow
             (general_linear_group(finite_adele_ring(ring_of_integers l)))
             (ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg)) j x) =
         sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
           (sigma_gl (k,l) h p sg) j (semilocal_component (k,l) h p x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM THEN
  ASM_SIMP_TAC[ORBTC_SEMILOCAL_COMPONENT_HOM;
               ORBTC_SEMILOCAL_COMPONENT_SIGMA] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_FINITE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let ORBTC_COMPONENT_TRACE_DET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool)
    (m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ring_matrix (finite_adele_ring(ring_of_integers l)) m
     ==> ring_matrix_trace (completion_fibre (k,l) h p)
           (semilocal_component (k,l) h p m) =
         semilocal_eval (k,l) h p
           (ring_matrix_trace (finite_adele_ring(ring_of_integers l)) m) /\
         ring_matrix_det (completion_fibre (k,l) h p)
           (semilocal_component (k,l) h p m) =
         semilocal_eval (k,l) h p
           (ring_matrix_det (finite_adele_ring(ring_of_integers l)) m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[semilocal_component] THENL
   [MATCH_MP_TAC RING_MATRIX_TRACE_MAP; MATCH_MP_TAC RING_MATRIX_DET_MAP] THEN
  ASM_SIMP_TAC[ORBTC_SEMILOCAL_EVAL_HOM]);;

(* ------------------------------------------------------------------------- *)
(* The principal adelic matrix of m in GL2(l) lies in GL2 of the adeles, and *)
(* its finite part in GL2 of the finite adeles.                              *)
(* ------------------------------------------------------------------------- *)

let ORBTC_RATIONAL_FINITE = prove
 (`!(l:B ring) (m:B^2^2).
     number_field l /\ m IN group_carrier(general_linear_group l)
     ==> ring_matrix_map (adele_map l) m IN
         group_carrier(general_linear_group(adele_ring l)) /\
         ((lambda i j. SND((ring_matrix_map (adele_map l) m)$i$j)):
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
         group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map l) (m:B^2^2) IN
    group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `adele_ring (l:B ring)`;
                   `adele_map (l:B ring)`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_matrix_map (adele_map l) (m:B^2^2) IN
    group_carrier(general_linear_group(adele_ring l))` THEN
  REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ring_matrix_map] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted norm of the component of d at a prime p of k is regular       *)
(* semisimple (it is the image of the norm of d, conjugate to h c).          *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_REGULAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (c:A^2^2) (d:B^2^2) (y:B^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree(k,l) h) d) y)
     ==> gl2_regular_semisimple (completion_fibre (k,l) h p)
           (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
              (sigma_gl (k,l) h p sg) (extension_degree(k,l) h)
              (ring_matrix_map (completion_fibre_map (k,l) h p) d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_SG_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    ORBTC_FIBRE_MAP_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
      (extension_degree(k:A ring,l:B ring) (h:A->B)) (d:B^2^2) IN
    group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
      (sigma_gl (k,l) h p sg) (extension_degree(k,l) h)
      (ring_matrix_map (completion_fibre_map (k,l) h p) d) =
    ring_matrix_map (completion_fibre_map (k:A ring,l:B ring) (h:A->B) p)
      (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
         (extension_degree(k,l) h) (d:B^2^2))`
  SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
  EXISTS_TAC `l:B ring` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP];
    MATCH_MP_TAC ORBTC_NORM_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `c:A^2^2`; `y:B^2^2`] THEN
    ASM_REWRITE_TAC[ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Equal trace and determinant of the twisted norms over the finite adeles   *)
(* give equal trace and determinant of the local twisted norms.              *)
(* ------------------------------------------------------------------------- *)

let ORBTC_LOCAL_TRACE_DET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
    (ea:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) eb j.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ea IN group_carrier
            (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
     eb IN group_carrier
            (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) j ea) =
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) j eb) /\
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) j ea) =
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) j eb)
     ==> ring_matrix_trace (completion_fibre (k,l) h p)
           (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
              (sigma_gl (k,l) h p sg) j (semilocal_component (k,l) h p ea)) =
         ring_matrix_trace (completion_fibre (k,l) h p)
           (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
              (sigma_gl (k,l) h p sg) j (semilocal_component (k,l) h p eb)) /\
         ring_matrix_det (completion_fibre (k,l) h p)
           (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
              (sigma_gl (k,l) h p sg) j (semilocal_component (k,l) h p ea)) =
         ring_matrix_det (completion_fibre (k,l) h p)
           (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h p))
              (sigma_gl (k,l) h p sg) j (semilocal_component (k,l) h p eb))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_FINITE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers (l:B ring)))
     (sigma_norm_pow
       (general_linear_group(finite_adele_ring(ring_of_integers l)))
       (ring_matrix_map
         (finite_adele_transport (ring_of_integers l,ring_of_integers l)
            (sg:B->B))) j
       (ea:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)) /\
    ring_matrix (finite_adele_ring(ring_of_integers l))
     (sigma_norm_pow
       (general_linear_group(finite_adele_ring(ring_of_integers l)))
       (ring_matrix_map
         (finite_adele_transport (ring_of_integers l,ring_of_integers l)
            sg)) j
       (eb:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
    `ea:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`; `j:num`]
   ORBTC_COMPONENT_NORM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
    `eb:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`; `j:num`]
   ORBTC_COMPONENT_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ORBTC_COMPONENT_TRACE_DET]);;

(* ------------------------------------------------------------------------- *)
(* Local solvability: an element e of GL2 of the finite adeles of l whose    *)
(* twisted norm has the trace and determinant of the norm of d is, at every  *)
(* prime p of k, twisted conjugate to d in GL2 of the fibre ring.            *)
(* ------------------------------------------------------------------------- *)

let ORBTC_FINITE_LOCAL_SOLVABLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    (e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) (p:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree(k,l) h) d) y) /\
     e IN group_carrier
           (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h) e) =
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h)
         ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j)):
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)) /\
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h) e) =
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h)
         ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j)):
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> ?x. x IN group_carrier
                   (general_linear_group(completion_fibre (k,l) h p)) /\
             semilocal_component (k,l) h p e =
             group_mul (general_linear_group(completion_fibre (k,l) h p))
               (group_inv (general_linear_group(completion_fibre (k,l) h p)) x)
               (group_mul (general_linear_group(completion_fibre (k,l) h p))
                  (ring_matrix_map (completion_fibre_map (k,l) h p) d)
                  (sigma_gl (k,l) h p sg x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ORBTC_LOCAL_NORM_FIBRE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] ORBTC_RATIONAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBTC_SEMILOCAL_COMPONENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `(lambda i j. SND((ring_matrix_map (adele_map (l:B ring))
                         (d:B^2^2))$i$j)):
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `extension_degree(k:A ring,l:B ring) (h:A->B)`]
   ORBTC_LOCAL_TRACE_DET) THEN
  ASM_REWRITE_TAC[ORBG_SEMILOCAL_COMPONENT_RATIONAL] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `(lambda i j. SND((ring_matrix_map (adele_map (l:B ring))
                          (d:B^2^2))$i$j)):
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`) THEN
    ASM_REWRITE_TAC[ORBG_SEMILOCAL_COMPONENT_RATIONAL];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ORBTC_LOCAL_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`c:A^2^2`; `y:B^2^2`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integral solvability at all but finitely many primes: outside the primes  *)
(* that are bad for c, d, y (ORB_RATIONAL_GOOD_PRIMES) and those where e is  *)
(* not integral, the local conjugator can be taken in the integral set.      *)
(* ------------------------------------------------------------------------- *)

let ORBTC_FINITE_INTEGRAL_SOLVABLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    (e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree(k,l) h) d) y) /\
     e IN group_carrier
           (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h) e) =
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h)
         ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j)):
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)) /\
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h) e) =
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h)
         ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j)):
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2))
     ==> FINITE
          {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
               ~(?x. x IN group_carrier
                        (general_linear_group(completion_fibre (k,l) h p)) /\
                      semilocal_component (k,l) h p e =
                      group_mul
                       (general_linear_group(completion_fibre (k,l) h p))
                       (group_inv
                         (general_linear_group(completion_fibre (k,l) h p)) x)
                       (group_mul
                         (general_linear_group(completion_fibre (k,l) h p))
                         (ring_matrix_map (completion_fibre_map (k,l) h p) d)
                         (sigma_gl (k,l) h p sg x)) /\
                     x IN semilocal_integral_set (k,l) h p)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN gl2_elliptic_cell k` THEN
    SIMP_TAC[gl2_elliptic_cell; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`] ORB_RATIONAL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   ORBTC_SEMILOCAL_COMPONENT_INTEGRAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`;
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`; `p:A->bool`]
   ORBTC_FINITE_LOCAL_SOLVABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`; `p:A->bool`;
    `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   ORBTC_LOCAL_NORM_FIBRE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ORBTC_SEMILOCAL_INTEGRAL_SET_SUBSET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm theorem over the finite adeles of l: e in GL2 of the finite      *)
(* adeles whose twisted norm has the trace and the determinant of the norm   *)
(* of (the finite part of) d is twisted conjugate to d. Local solvability    *)
(* at every prime of k, integral solvability at almost all of them, and the  *)
(* gluing of GL2 (GROUP_TWISTED_CONJ_LOCAL_GLOBAL).                          *)
(* ------------------------------------------------------------------------- *)

let ORBTC_FINITE_NORM_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    (e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree(k,l) h) d) y) /\
     e IN group_carrier
           (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h) e) =
     ring_matrix_trace (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h)
         ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j)):
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)) /\
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h) e) =
     ring_matrix_det (finite_adele_ring(ring_of_integers l))
       (sigma_norm_pow
         (general_linear_group(finite_adele_ring(ring_of_integers l)))
         (ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l)
              sg)) (extension_degree(k,l) h)
         ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j)):
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2))
     ==> ?x. x IN group_carrier
                   (general_linear_group
                     (finite_adele_ring(ring_of_integers l))) /\
             e = group_mul
                  (general_linear_group(finite_adele_ring(ring_of_integers l)))
                  (group_inv
                    (general_linear_group
                      (finite_adele_ring(ring_of_integers l))) x)
                  (group_mul
                    (general_linear_group
                      (finite_adele_ring(ring_of_integers l)))
                    (lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j))
                    (ring_matrix_map
                      (finite_adele_transport
                        (ring_of_integers l,ring_of_integers l) sg) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] ORBTC_RATIONAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_FINITE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(finite_adele_ring(ring_of_integers (l:B ring))):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `ring_matrix_map
      (finite_adele_transport (ring_of_integers (l:B ring),ring_of_integers l)
         (sg:B->B)):
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k})}`;
    `\p. general_linear_group(completion_fibre (k:A ring,l:B ring)
                                (h:A->B) p):
         (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `\p. semilocal_component (k:A ring,l:B ring) (h:A->B) p`;
    `\p. sigma_gl (k:A ring,l:B ring) (h:A->B) p sg`;
    `\p. semilocal_integral_set (k:A ring,l:B ring) (h:A->B) p`;
    `(lambda i j. SND((ring_matrix_map (adele_map (l:B ring))
                         (d:B^2^2))$i$j)):
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   GROUP_TWISTED_CONJ_LOCAL_GLOBAL) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC;
    ORBG_SEMILOCAL_COMPONENT_RATIONAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTC_SEMILOCAL_COMPONENT_HOM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTC_SEMILOCAL_COMPONENT_SIGMA THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTC_SEMILOCAL_COMPONENT_INJ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC
     `f:(A->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    STRIP_TAC THEN MATCH_MP_TAC ORBTC_GL_GLUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTC_FINITE_LOCAL_SOLVABLE THEN
    MAP_EVERY EXISTS_TAC [`c:A^2^2`; `y:B^2^2`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBTC_FINITE_INTEGRAL_SOLVABLE THEN
    MAP_EVERY EXISTS_TAC [`c:A^2^2`; `y:B^2^2`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic vectors over the infinite adeles: for a 2 x 2 matrix [a b; c e]    *)
(* over the infinite adele ring of k with unit discriminant there is a       *)
(* vector (p,q) such that (p,q) and its image form an invertible matrix      *)
(* (at each embedding one of (1,0), (0,1), (1,1), chosen compatibly with     *)
(* complex conjugation). The local lemma cycinf of                           *)
(* FLT/archsplitmatch.ml (inside EXISTS_ISSECTIONFNON_INFINITEADELERING_..   *)
(* there), with its proof.                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBTC_INFINITE_ADELE_CYCLIC_VECTOR =
  let rpow = prove
   (`!(k:A ring) z n. ring_pow (infinite_adele_ring k) z n =
                      RESTRICTION (complex_embeddings k) (\em. z em pow n)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; INFINITE_ADELE_RING; complex_pow; BETA_THM] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION])
  and rnum = prove
   (`!(k:A ring) n. ring_of_num (infinite_adele_ring k) n =
                    RESTRICTION (complex_embeddings k) (\em. Cx(&n))`,
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; INFINITE_ADELE_RING; BETA_THM] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; ADD1; GSYM REAL_OF_NUM_ADD; CX_ADD])
  and uni = prove
   (`!(k:A ring) z. ring_unit (infinite_adele_ring k) z <=>
       z IN ring_carrier(infinite_adele_ring k) /\
       !s. s IN complex_embeddings k ==> ~(z s = Cx(&0))`,
    (* FLT/infinite_adele_mixed.ml *)
    ACCEPT_TAC RING_UNIT_INFINITE_ADELE) in
  prove
  (`!k:A ring. !a b c e. a IN ring_carrier (infinite_adele_ring k) /\ b IN
    ring_carrier
   (infinite_adele_ring k) /\ c IN ring_carrier (infinite_adele_ring k) /\ e
     IN ring_carrier
   (infinite_adele_ring k) /\ ring_unit (infinite_adele_ring k) (ring_sub
     (infinite_adele_ring k)
   (ring_pow (infinite_adele_ring k) (ring_add (infinite_adele_ring k) a e) 2)
     (ring_mul
   (infinite_adele_ring k) (ring_of_num (infinite_adele_ring k) 4) (ring_sub
     (infinite_adele_ring k)
   (ring_mul (infinite_adele_ring k) a e) (ring_mul (infinite_adele_ring k) b
     c)))) ==> ?p q. p IN
   ring_carrier (infinite_adele_ring k) /\ q IN ring_carrier
     (infinite_adele_ring k) /\ ring_unit
   (infinite_adele_ring k) (ring_sub (infinite_adele_ring k) (ring_mul
     (infinite_adele_ring k) p
   (ring_add (infinite_adele_ring k) (ring_mul (infinite_adele_ring k) c p)
     (ring_mul
   (infinite_adele_ring k) e q))) (ring_mul (infinite_adele_ring k) (ring_add
     (infinite_adele_ring k)
   (ring_mul (infinite_adele_ring k) a p) (ring_mul (infinite_adele_ring k) b
     q)) q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[uni] THEN STRIP_TAC THEN
  EXISTS_TAC `RESTRICTION (complex_embeddings k) (\em. if
    (c:(A->complex)->complex) em = Cx(&0) then
     (if (b:(A->complex)->complex) em = Cx(&0) then Cx(&1) else Cx(&0)) else
       Cx(&1))` THEN
  EXISTS_TAC `RESTRICTION (complex_embeddings k) (\em. if
    (c:(A->complex)->complex) em = Cx(&0) then Cx(&1) else Cx(&0))` THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
   [SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
     RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    CONJ_TAC THEN X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    (SUBGOAL_THEN `(b:(A->complex)->complex) (RESTRICTION (ring_carrier k)
      (cnj o em)) = cnj((b:(A->complex)->complex) em) /\
                  (c:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj
                    o em)) = cnj((c:(A->complex)->complex) em)`
     (fun th -> REWRITE_TAC[th; CNJ_EQ_0]) THENL
     [UNDISCH_TAC `(b:(A->complex)->complex) IN
       ring_carrier(infinite_adele_ring k)` THEN
      UNDISCH_TAC `(c:(A->complex)->complex) IN
        ring_carrier(infinite_adele_ring k)` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[];
      MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[CNJ_CX])
       [`(c:(A->complex)->complex) em = Cx(&0)`;
        `(b:(A->complex)->complex) em = Cx(&0)`]]);
    STRIP_TAC THEN CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
              MATCH_MP_TAC RING_ADD) THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
                ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; INFINITE_ADELE_RING_SUB; rpow; rnum;
      BETA_THM] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MAP_EVERY (fun t -> ASM_CASES_TAC t THEN POP_ASSUM(fun th ->
      REWRITE_TAC[th] THEN MP_TAC th))
     [`(c:(A->complex)->complex) s = Cx(&0)`; `(b:(A->complex)->complex) s =
       Cx(&0)`] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Two elements of GL2 of the infinite adeles of k with the same trace and   *)
(* determinant, one of them regular semisimple, are conjugate. (The pattern  *)
(* of the local lemma SPM_CONJ_INF of FLT/archsplitmatch.ml:                 *)
(* GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET with the cyclic vectors.)     *)
(* ------------------------------------------------------------------------- *)

let ORBTC_INFINITE_ADELE_CONJUGATE = prove
 (`!(k:A ring) (m:((A->complex)->complex)^2^2) n.
     m IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     n IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix_trace (infinite_adele_ring k) n =
     ring_matrix_trace (infinite_adele_ring k) m /\
     ring_matrix_det (infinite_adele_ring k) n =
     ring_matrix_det (infinite_adele_ring k) m /\
     gl2_regular_semisimple (infinite_adele_ring k) m
     ==> ?x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             n = group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv (general_linear_group(infinite_adele_ring k)) x)
                   (group_mul (general_linear_group(infinite_adele_ring k))
                      m x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                 `m:((A->complex)->complex)^2^2`]
    GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (infinite_adele_ring k) (u:((A->complex)->complex)^2^2)`
    ASSUME_TAC THENL [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:((A->complex)->complex)^2^2)$1$1 IN
      ring_carrier(infinite_adele_ring k) /\
      u$1$2 IN ring_carrier(infinite_adele_ring k) /\
      u$2$1 IN ring_carrier(infinite_adele_ring k) /\
      u$2$2 IN ring_carrier(infinite_adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`infinite_adele_ring (k:A ring)`;
        `(u:((A->complex)->complex)^2^2)$1$1`;
        `(u:((A->complex)->complex)^2^2)$1$2`;
        `(u:((A->complex)->complex)^2^2)$2$1`;
        `(u:((A->complex)->complex)^2^2)$2$2`] RING_MATRIX_MAT2) THEN
      REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `k:A ring` ORBTC_INFINITE_ADELE_CYCLIC_VECTOR) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(u:((A->complex)->complex)^2^2)$1$1`;
      `(u:((A->complex)->complex)^2^2)$1$2`;
      `(u:((A->complex)->complex)^2^2)$2$1`;
      `(u:((A->complex)->complex)^2^2)$2$2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                     `u:((A->complex)->complex)^2^2`]
        RING_MATRIX_TRACE_DET_2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[GSYM(CONJUNCT1 th); GSYM(CONJUNCT2 th)]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:(A->complex)->complex`
       (X_CHOOSE_THEN `q:(A->complex)->complex` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`p:(A->complex)->complex`; `q:(A->complex)->complex`] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `n:((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The Galois twist of GL2 of the infinite adeles of l.                      *)
(* ------------------------------------------------------------------------- *)

let ORBTC_INFINITE_TRANSPORT_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     sg IN group_carrier(galois_group(k,l) h)
     ==> infinite_adele_transport (l,l) sg =
         (\z. RESTRICTION (complex_embeddings l)
                (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
         ring_homomorphism (infinite_adele_ring l,infinite_adele_ring l)
           (infinite_adele_transport (l,l) sg) /\
         group_homomorphism
          (general_linear_group(infinite_adele_ring l):
           (((B->complex)->complex)^2^2)group,
           general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg)) /\
         (!x:((B->complex)->complex)^2^2.
            x IN group_carrier(general_linear_group(infinite_adele_ring l))
            ==> ring_matrix_map (infinite_adele_transport (l,l) sg) x IN
                group_carrier(general_linear_group(infinite_adele_ring l)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_SG_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; infinite_adele_transport]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (infinite_adele_ring l,infinite_adele_ring l)
      (infinite_adele_transport (l,l) (sg:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The j-th component of the theta map of FLT/archsplittheta.ml is a ring    *)
(* homomorphism from the infinite adeles of l to those of k (the first step  *)
(* of the proof of SPM_THETA_GL_COMPONENT there).                            *)
(* ------------------------------------------------------------------------- *)

let ORBTC_THETA_RING_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n j.
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\ j <= SUC n
     ==> ring_homomorphism (infinite_adele_ring l,infinite_adele_ring k)
           (\z. RESTRICTION (complex_embeddings k)
                  (\f. z (RESTRICTION (ring_carrier l)
                           (\x. iota (group_pow (galois_group(k,l) h)
                                        sg j x) f))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `(\y:num->(A->complex)->complex. y j) o
    (\z. RESTRICTION (0..SUC n)
           (\j. RESTRICTION (complex_embeddings k)
                  (\f. z (RESTRICTION (ring_carrier l)
                           (\x. (iota:B->(A->complex)->complex)
                                (group_pow (galois_group(k:A ring,l:B ring)
                                              (h:A->B)) (sg:B->B) j x)
                                f)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `product_ring (0..SUC n) (\j. infinite_adele_ring (k:A ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SPM_THETA_RING_HOM THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\j:num. infinite_adele_ring (k:A ring)`; `0..SUC n`;
                     `j:num`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0]];
    ASM_REWRITE_TAC[o_THM; RESTRICTION; IN_NUMSEG; LE_0]]);;

(* ------------------------------------------------------------------------- *)
(* The norm theorem at infinity, first kind: an archimedean algebra          *)
(* embedding iota of l over k exists (the infinite places of k split in l).  *)
(* The theta map of FLT/archsplittheta.ml identifies GL2 of the infinite     *)
(* adeles of l with n + 2 copies of GL2 of the infinite adeles of k, and sg  *)
(* with the cyclic shift (SPM_THETA_GL_ISO, SPM_THETA_GL_SHIFT); then        *)
(* GROUP_TWISTED_CONJ_PRODUCT_SHIFT and ORBTC_INFINITE_ADELE_CONJUGATE.      *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ARCH_NORM_FIBRE_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (iota:B->(A->complex)->complex) (d:((B->complex)->complex)^2^2) e.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     arch_algebra_embedding (k,l) h iota /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     e IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     gl2_regular_semisimple (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d) /\
     ring_matrix_trace (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_trace (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d) /\
     ring_matrix_det (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_det (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d)
     ==> ?x. x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
             e = group_mul (general_linear_group(infinite_adele_ring l))
                   (group_inv (general_linear_group(infinite_adele_ring l)) x)
                   (group_mul (general_linear_group(infinite_adele_ring l)) d
                      (ring_matrix_map (infinite_adele_transport (l,l) sg)
                         x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th)))
              [0;1;2;3;4;5;6;7;8;9] THEN
    MP_TAC(el 10 (CONJUNCTS th)) THEN
    MP_TAC(el 11 (CONJUNCTS th)) THEN
    MP_TAC(el 12 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_INFINITE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `?n. extension_degree(k:A ring,l:B ring) (h:A->B) = n + 2`
  (X_CHOOSE_THEN `n:num` (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th))
  THENL
   [EXISTS_TAC `extension_degree(k:A ring,l:B ring) (h:A->B) - 2` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "det") THEN DISCH_THEN(LABEL_TAC "tr") THEN
  DISCH_THEN(LABEL_TAC "reg") THEN
  ABBREV_TAC
   `tj = \(j:num) (z:(B->complex)->complex).
           RESTRICTION (complex_embeddings (k:A ring))
             (\f. z (RESTRICTION (ring_carrier (l:B ring))
                      (\x. (iota:B->(A->complex)->complex)
                           (group_pow (galois_group(k,l) (h:A->B))
                                      (sg:B->B) j x) f)))` THEN
  SUBGOAL_THEN
   `!j. j <= SUC n
        ==> ring_homomorphism (infinite_adele_ring l,infinite_adele_ring k)
              ((tj:num->((B->complex)->complex)->(A->complex)->complex) j)`
  (LABEL_TAC "thom") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "tj" THEN
    MATCH_MP_TAC ORBTC_THETA_RING_HOM THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= SUC n
        ==> group_homomorphism
             (general_linear_group(infinite_adele_ring l):
              (((B->complex)->complex)^2^2)group,
              general_linear_group(infinite_adele_ring k))
             (ring_matrix_map
               ((tj:num->((B->complex)->complex)->(A->complex)->complex) j))`
  (LABEL_TAC "ghom") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (general_linear_group(infinite_adele_ring l):
      (((B->complex)->complex)^2^2)group,
      product_group (0..SUC n)
        (\j. general_linear_group(infinite_adele_ring (k:A ring))))
     (\x. RESTRICTION (0..SUC n)
           (\j. ring_matrix_map
                 ((tj:num->((B->complex)->complex)->(A->complex)->complex) j)
                 x))`
  (LABEL_TAC "giso") THENL
   [EXPAND_TAC "tj" THEN
    MATCH_MP_TAC(INST_TYPE [`:2`,`:N`] SPM_THETA_GL_ISO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x. j <= SUC n /\
          x IN group_carrier(general_linear_group(infinite_adele_ring l))
          ==> ring_matrix_map
               ((tj:num->((B->complex)->complex)->(A->complex)->complex) j)
               (ring_matrix_map (infinite_adele_transport (l,l) sg)
                  (x:((B->complex)->complex)^2^2)) =
              ring_matrix_map (tj ((j + 1) MOD (n + 2))) x`
  (LABEL_TAC "gshift") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `n:num`; `x:((B->complex)->complex)^2^2`]
     (INST_TYPE [`:2`,`:N`] SPM_THETA_GL_SHIFT)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `j:num`) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    EXPAND_TAC "tj" THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP ORBTC_INFINITE_TRANSPORT_GL th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group(infinite_adele_ring l))
      (ring_matrix_map (infinite_adele_transport (l,l) sg)) (n + 2)
      (d:((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l)) /\
    sigma_norm_pow (general_linear_group(infinite_adele_ring l))
      (ring_matrix_map (infinite_adele_transport (l,l) sg)) (n + 2)
      (e:((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring l)
     (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
        (ring_matrix_map (infinite_adele_transport (l,l) sg)) (n + 2)
        (d:((B->complex)->complex)^2^2)) /\
    ring_matrix (infinite_adele_ring l)
     (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
        (ring_matrix_map (infinite_adele_transport (l,l) sg)) (n + 2)
        (e:((B->complex)->complex)^2^2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        ring_matrix_map
         ((tj:num->((B->complex)->complex)->(A->complex)->complex) 0)
         (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
            (ring_matrix_map (infinite_adele_transport (l,l) sg)) (n + 2)
            (e:((B->complex)->complex)^2^2)) =
        group_mul (general_linear_group(infinite_adele_ring k))
         (group_inv (general_linear_group(infinite_adele_ring k)) z)
         (group_mul (general_linear_group(infinite_adele_ring k))
           (ring_matrix_map (tj 0)
             (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
                (ring_matrix_map (infinite_adele_transport (l,l) sg)) (n + 2)
                (d:((B->complex)->complex)^2^2))) z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC ORBTC_INFINITE_ADELE_CONJUGATE THEN
    USE_THEN "ghom" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LE_0; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "thom" (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_0] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (l:B ring)`; `infinite_adele_ring (k:A ring)`;
      `(tj:num->((B->complex)->complex)->(A->complex)->complex) 0`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_TRACE_MAP)) THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (l:B ring)`; `infinite_adele_ring (k:A ring)`;
      `(tj:num->((B->complex)->complex)->(A->complex)->complex) 0`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_DET_MAP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
    EXISTS_TAC `infinite_adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (l:B ring)):
     (((B->complex)->complex)^2^2)group`;
    `general_linear_group(infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^2^2)group`;
    `ring_matrix_map (infinite_adele_transport (l:B ring,l) (sg:B->B)):
     ((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `\j. (ring_matrix_map
           ((tj:num->((B->complex)->complex)->(A->complex)->complex) j):
          ((B->complex)->complex)^2^2->((A->complex)->complex)^2^2)`;
    `SUC n`; `d:((B->complex)->complex)^2^2`;
    `e:((B->complex)->complex)^2^2`; `z:((A->complex)->complex)^2^2`]
   GROUP_TWISTED_CONJ_PRODUCT_SHIFT) THEN
  REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Infinity, second kind: k has one infinite place, real, and l has degree 2 *)
(* over k and no real place. Then the infinite adele ring of l is the field  *)
(* of complex numbers (evaluation at the embedding of the one place of l),   *)
(* and the Galois twist is complex conjugation (CR_ARCH_RING_ISO_COMPLEX,    *)
(* CR_ARCH_QUADRATIC_PLACES, CR_ARCH_BASE_CHANGE_COMPONENT).                 *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ARCH_REAL_COORDINATES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->real).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ extension_degree(k,l) h = 2 /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     infinite_places k = {v} /\ v IN real_infinite_places k /\
     real_infinite_places l = {}
     ==> ?(ev:((B->complex)->complex)->complex)
          (inc:complex->(B->complex)->complex).
           ring_homomorphism (infinite_adele_ring l,complex_ring) ev /\
           ring_homomorphism (complex_ring,infinite_adele_ring l) inc /\
           (!z. z IN ring_carrier(infinite_adele_ring l)
                ==> inc(ev z) = z) /\
           (!c. ev(inc c) = c) /\
           (!z. z IN ring_carrier(infinite_adele_ring l)
                ==> ev(infinite_adele_transport (l,l) sg z) = cnj(ev z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w:B->real. w IN infinite_places l` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!x:B. x IN ring_carrier l ==> sg x = x)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(sg = group_id(galois_group(k:A ring,l:B ring) h))` THEN
    REWRITE_TAC[GALOIS_GROUP; FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; permutes] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    CR_ARCH_QUADRATIC_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_RING_ISO_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->real`;
                 `w:B->real`] CR_ARCH_BASE_CHANGE_COMPONENT) THEN
  ASM_REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring) w)`;
    `\c. RESTRICTION (complex_embeddings (l:B ring))
          (\em:B->complex.
              if em = infinite_place_embedding l w then c else cnj c)`] THEN
  REWRITE_TAC[infinite_adele_transport] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm theorem at infinity, second kind (the place C over R): the       *)
(* coordinates above turn GL2 of the infinite adeles of l into GL2 of the    *)
(* complex numbers with the twist ring_matrix_map cnj; there the norm        *)
(* theorem is GENERAL_LINEAR_GROUP_2_NORM_FIBRE_TWISTED_CONJ of              *)
(* FLT/twistednorm.ml for the Galois extension C over R.                     *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ARCH_NORM_FIBRE_REAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->real)
    (d:((B->complex)->complex)^2^2) e.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     infinite_places k = {v} /\ v IN real_infinite_places k /\
     extension_degree(k,l) h = 2 /\ real_infinite_places l = {} /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     e IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     gl2_regular_semisimple (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d) /\
     ring_matrix_trace (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_trace (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d) /\
     ring_matrix_det (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_det (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d)
     ==> ?x. x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
             e = group_mul (general_linear_group(infinite_adele_ring l))
                   (group_inv (general_linear_group(infinite_adele_ring l)) x)
                   (group_mul (general_linear_group(infinite_adele_ring l)) d
                      (ring_matrix_map (infinite_adele_transport (l,l) sg)
                         x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th)))
              [0;1;2;3;4;5;6;7;8;10;11;12] THEN
    MP_TAC(el 13 (CONJUNCTS th)) THEN
    MP_TAC(el 14 (CONJUNCTS th)) THEN
    MP_TAC(el 15 (CONJUNCTS th)) THEN
    MP_TAC(el 9 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_INFINITE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  DISCH_THEN(LABEL_TAC "det") THEN DISCH_THEN(LABEL_TAC "tr") THEN
  DISCH_THEN(LABEL_TAC "reg") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->real`]
    ORBTC_ARCH_REAL_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ev:((B->complex)->complex)->complex`
   (X_CHOOSE_THEN `inc:complex->(B->complex)->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "evhom") (CONJUNCTS_THEN2
       (LABEL_TAC "inchom") (CONJUNCTS_THEN2 (LABEL_TAC "incev")
       (CONJUNCTS_THEN2 (LABEL_TAC "evinc") (LABEL_TAC "evtw"))))))) THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (l:B ring)`; `complex_ring`;
    `ev:((B->complex)->complex)->complex`;
    `inc:complex->(B->complex)->complex`]
   (INST_TYPE [`:2`,`:N`] GROUP_ISOMORPHISMS_RING_MATRIX_MAP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "giso") THEN
  SUBGOAL_THEN
   `!x:((B->complex)->complex)^2^2.
      x IN group_carrier(general_linear_group(infinite_adele_ring l))
      ==> ring_matrix_map (infinite_adele_transport (l,l) sg) x IN
          group_carrier(general_linear_group(infinite_adele_ring l)) /\
          ring_matrix_map (ev:((B->complex)->complex)->complex)
            (ring_matrix_map (infinite_adele_transport (l,l) sg) x) =
          ring_matrix_map cnj (ring_matrix_map ev x)`
  (LABEL_TAC "tw") THENL
   [REPEAT STRIP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP) THEN
    (* CART_EQ twice only: the entries are complex numbers, vectors too *)
    GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    USE_THEN "evtw" MATCH_MP_TAC THEN
    UNDISCH_TAC
     `ring_matrix (infinite_adele_ring l)
        (x:((B->complex)->complex)^2^2)` THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group(infinite_adele_ring l))
      (ring_matrix_map (infinite_adele_transport (l,l) sg)) 2
      (d:((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l)) /\
    sigma_norm_pow (general_linear_group(infinite_adele_ring l))
      (ring_matrix_map (infinite_adele_transport (l,l) sg)) 2
      (e:((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "giso" (STRIP_ASSUME_TAC o REWRITE_RULE[group_isomorphisms]) THEN
  SUBGOAL_THEN
   `!m:((B->complex)->complex)^2^2.
      m IN group_carrier(general_linear_group(infinite_adele_ring l))
      ==> ring_matrix_map (ev:((B->complex)->complex)->complex) m IN
          group_carrier(general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (general_linear_group(infinite_adele_ring l):
        (((B->complex)->complex)^2^2)group,
        general_linear_group complex_ring)
       (ring_matrix_map (ev:((B->complex)->complex)->complex))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:((B->complex)->complex)^2^2.
      m IN group_carrier(general_linear_group(infinite_adele_ring l))
      ==> ring_matrix_map (ev:((B->complex)->complex)->complex)
            (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
               (ring_matrix_map (infinite_adele_transport (l,l) sg)) 2 m) =
          sigma_norm_pow (general_linear_group complex_ring)
            (ring_matrix_map cnj) 2 (ring_matrix_map ev m)`
  (LABEL_TAC "nt") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring l)
     (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
        (ring_matrix_map (infinite_adele_transport (l,l) sg)) 2
        (d:((B->complex)->complex)^2^2)) /\
    ring_matrix (infinite_adele_ring l)
     (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
        (ring_matrix_map (infinite_adele_transport (l,l) sg)) 2
        (e:((B->complex)->complex)^2^2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Cx`; `real_ring`; `complex_ring`; `cnj`;
    `ring_matrix_map (ev:((B->complex)->complex)->complex)
       (d:((B->complex)->complex)^2^2)`;
    `ring_matrix_map (ev:((B->complex)->complex)->complex)
       (e:((B->complex)->complex)^2^2)`]
   GENERAL_LINEAR_GROUP_2_NORM_FIBRE_TWISTED_CONJ) THEN
  REWRITE_TAC[FINITE_EXTENSION_REAL_COMPLEX; EXTENSION_DEGREE_REAL_COMPLEX;
              REAL_RING_CHAR; CNJ_IN_GALOIS_GROUP_REAL_COMPLEX;
              GALOIS_GROUP_REAL_COMPLEX_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    REMOVE_THEN "nt" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`infinite_adele_ring (l:B ring)`; `complex_ring`;
        `ev:((B->complex)->complex)->complex`;
        `sigma_norm_pow (general_linear_group(infinite_adele_ring l))
           (ring_matrix_map (infinite_adele_transport (l,l) sg)) 2
           (d:((B->complex)->complex)^2^2)`]
       CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[gl2_regular_semisimple] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (l:B ring)`; `complex_ring`;
      `ev:((B->complex)->complex)->complex`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_TRACE_MAP)) THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (l:B ring)`; `complex_ring`;
      `ev:((B->complex)->complex)->complex`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_DET_MAP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:complex^2^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (l:B ring)):
     (((B->complex)->complex)^2^2)group`;
    `general_linear_group complex_ring:(complex^2^2)group`;
    `ring_matrix_map (ev:((B->complex)->complex)->complex):
     ((B->complex)->complex)^2^2->complex^2^2`;
    `ring_matrix_map (inc:complex->(B->complex)->complex):
     complex^2^2->((B->complex)->complex)^2^2`;
    `ring_matrix_map (infinite_adele_transport (l:B ring,l) (sg:B->B)):
     ((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `ring_matrix_map cnj:complex^2^2->complex^2^2`]
   GROUP_TWISTED_CONJ_ISOMORPHIC_IMAGE) THEN
  EXISTS_TAC `y:complex^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
              GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN ASM_SIMP_TAC[GROUP_INV] THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `cnj`]
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_CNJ; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm theorem at infinity for both kinds of cbd_arch_kind.             *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ARCH_NORM_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (d:((B->complex)->complex)^2^2) e.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     cbd_arch_kind (k,l) h /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     e IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     gl2_regular_semisimple (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d) /\
     ring_matrix_trace (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_trace (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d) /\
     ring_matrix_det (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_det (infinite_adele_ring l)
       (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
          (ring_matrix_map (infinite_adele_transport (l,l) sg))
          (extension_degree(k,l) h) d)
     ==> ?x. x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
             e = group_mul (general_linear_group(infinite_adele_ring l))
                   (group_inv (general_linear_group(infinite_adele_ring l)) x)
                   (group_mul (general_linear_group(infinite_adele_ring l)) d
                      (ring_matrix_map (infinite_adele_transport (l,l) sg)
                         x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_kind] THEN STRIP_TAC THENL
   [MATCH_MP_TAC ORBTC_ARCH_NORM_FIBRE_SPLIT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `iota:B->(A->complex)->complex`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBTC_ARCH_NORM_FIBRE_REAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois twist of GL2 of the adeles of l, and its infinite and finite   *)
(* parts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ADELE_TRANSPORT_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field l /\ sg IN group_carrier(galois_group(k,l) h)
     ==> ring_homomorphism (adele_ring l,adele_ring l)
           (adele_transport (l,l) sg) /\
         group_homomorphism
          (general_linear_group(adele_ring l):
           ((((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group,
           general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg)) /\
         (!x:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
            x IN group_carrier(general_linear_group(adele_ring l))
            ==> ring_matrix_map (adele_transport (l,l) sg) x IN
                group_carrier(general_linear_group(adele_ring l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring l,adele_ring l)
      (adele_transport (l,l) (sg:B->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; ADELE_TRANSPORT_PAIRED;
                RING_HOMOMORPHISM_PAIRED2; ETA_AX] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2
        (MATCH_MP ORBTC_INFINITE_TRANSPORT_GL th))));
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
        ORBTC_FINITE_TRANSPORT_GL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[]]);;

let ORBTC_ADELIC_PARTS_HOM = prove
 (`!(l:B ring).
     group_homomorphism
      (general_linear_group(adele_ring l):
       ((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group,
       general_linear_group(infinite_adele_ring l))
      (ring_matrix_map FST) /\
     group_homomorphism
      (general_linear_group(adele_ring l):
       ((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group,
       general_linear_group(finite_adele_ring(ring_of_integers l)))
      (ring_matrix_map SND)`,
  GEN_TAC THEN REWRITE_TAC[adele_ring] THEN CONJ_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]);;

let ORBTC_ADELIC_PARTS_TRANSPORT = prove
 (`!(l:B ring) (sg:B->B)
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     ring_matrix_map FST (ring_matrix_map (adele_transport (l,l) sg) x) =
     ring_matrix_map (infinite_adele_transport (l,l) sg)
       (ring_matrix_map FST x) /\
     ring_matrix_map SND (ring_matrix_map (adele_transport (l,l) sg) x) =
     ring_matrix_map
       (finite_adele_transport (ring_of_integers l,ring_of_integers l) sg)
       (ring_matrix_map SND x)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  REWRITE_TAC[adele_transport; FST; SND]);;

let ORBTC_ADELIC_PARTS_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) j.
     number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> ring_matrix_map FST
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) j x) =
         sigma_norm_pow (general_linear_group(infinite_adele_ring l))
           (ring_matrix_map (infinite_adele_transport (l,l) sg)) j
           (ring_matrix_map FST x) /\
         ring_matrix_map SND
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) j x) =
         sigma_norm_pow
           (general_linear_group(finite_adele_ring(ring_of_integers l)))
           (ring_matrix_map
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)
                sg)) j
           (ring_matrix_map SND x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[ORBTC_ADELIC_PARTS_HOM; ORBTC_ADELIC_PARTS_TRANSPORT] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_ADELE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let ORBTC_ADELIC_PARTS_TRACE_DET = prove
 (`!(l:B ring)
    (m:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     ring_matrix (adele_ring l) m
     ==> ring_matrix_trace (infinite_adele_ring l) (ring_matrix_map FST m) =
         FST(ring_matrix_trace (adele_ring l) m) /\
         ring_matrix_det (infinite_adele_ring l) (ring_matrix_map FST m) =
         FST(ring_matrix_det (adele_ring l) m) /\
         ring_matrix_trace (finite_adele_ring(ring_of_integers l))
           (ring_matrix_map SND m) =
         SND(ring_matrix_trace (adele_ring l) m) /\
         ring_matrix_det (finite_adele_ring(ring_of_integers l))
           (ring_matrix_map SND m) =
         SND(ring_matrix_det (adele_ring l) m)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_TRACE_MAP; MATCH_MP_TAC RING_MATRIX_DET_MAP;
    MATCH_MP_TAC RING_MATRIX_TRACE_MAP; MATCH_MP_TAC RING_MATRIX_DET_MAP] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]);;

(* ------------------------------------------------------------------------- *)
(* The infinite part of the principal adelic matrix of d: its twisted norm   *)
(* is the image of the norm of d, hence regular semisimple.                  *)
(* ------------------------------------------------------------------------- *)

let ORBTC_RATIONAL_INFINITE_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (m:B^2^2) j.
     sg IN group_carrier(galois_group(k,l) h) /\
     m IN group_carrier(general_linear_group l)
     ==> ring_matrix_map FST (ring_matrix_map (adele_map l) m) =
         ring_matrix_map (infinite_adele_map l) m /\
         sigma_norm_pow (general_linear_group(infinite_adele_ring l))
           (ring_matrix_map (infinite_adele_transport (l,l) sg)) j
           (ring_matrix_map (infinite_adele_map l) m) =
         ring_matrix_map (infinite_adele_map l)
           (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) j m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
    REWRITE_TAC[adele_map; FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_SG_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               RING_HOMOMORPHISM_INFINITE_ADELE_MAP] THEN
  X_GEN_TAC `u:B^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP) THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INFINITE_ADELE_TRANSPORT_MAP THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_matrix l (u:B^2^2)` THEN
  REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let ORBTC_RATIONAL_INFINITE_REGULAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    j.
     field k /\ ~(ring_char k = 2) /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) j d)
          y)
     ==> gl2_regular_semisimple (infinite_adele_ring l)
           (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
              (ring_matrix_map (infinite_adele_transport (l,l) sg)) j
              (ring_matrix_map FST (ring_matrix_map (adele_map l) d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
                 `j:num`] ORBTC_RATIONAL_INFINITE_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_SG_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) j
      (d:B^2^2) IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
  EXISTS_TAC `l:B ring` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP];
    MATCH_MP_TAC ORBTC_NORM_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `c:A^2^2`; `y:B^2^2`] THEN
    ASM_REWRITE_TAC[]]);;

(* The finite part of an adelic matrix, in the two forms of the tree.        *)

let ORBTC_MATRIX_MAP_SND = prove
 (`!m:(P#Q)^2^2. ring_matrix_map SND m = (lambda i j. SND(m$i$j))`,
  REWRITE_TAC[ring_matrix_map]);;

(* ------------------------------------------------------------------------- *)
(* Equal trace and determinant of the twisted norms of two elements of GL2   *)
(* of the adeles give the same for their infinite and for their finite       *)
(* parts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ADELIC_PARTS_NORM_TRACE_DET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (ea:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
    (eb:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) j.
     number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
     ea IN group_carrier(general_linear_group(adele_ring l)) /\
     eb IN group_carrier(general_linear_group(adele_ring l)) /\
     ring_matrix_trace (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg)) j ea) =
     ring_matrix_trace (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg)) j eb) /\
     ring_matrix_det (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg)) j ea) =
     ring_matrix_det (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg)) j eb)
     ==> ring_matrix_trace (infinite_adele_ring l)
           (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
              (ring_matrix_map (infinite_adele_transport (l,l) sg)) j
              (ring_matrix_map FST ea)) =
         ring_matrix_trace (infinite_adele_ring l)
           (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
              (ring_matrix_map (infinite_adele_transport (l,l) sg)) j
              (ring_matrix_map FST eb)) /\
         ring_matrix_det (infinite_adele_ring l)
           (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
              (ring_matrix_map (infinite_adele_transport (l,l) sg)) j
              (ring_matrix_map FST ea)) =
         ring_matrix_det (infinite_adele_ring l)
           (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
              (ring_matrix_map (infinite_adele_transport (l,l) sg)) j
              (ring_matrix_map FST eb)) /\
         ring_matrix_trace (finite_adele_ring(ring_of_integers l))
           (sigma_norm_pow
             (general_linear_group(finite_adele_ring(ring_of_integers l)))
             (ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg)) j
             (ring_matrix_map SND ea)) =
         ring_matrix_trace (finite_adele_ring(ring_of_integers l))
           (sigma_norm_pow
             (general_linear_group(finite_adele_ring(ring_of_integers l)))
             (ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg)) j
             (ring_matrix_map SND eb)) /\
         ring_matrix_det (finite_adele_ring(ring_of_integers l))
           (sigma_norm_pow
             (general_linear_group(finite_adele_ring(ring_of_integers l)))
             (ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg)) j
             (ring_matrix_map SND ea)) =
         ring_matrix_det (finite_adele_ring(ring_of_integers l))
           (sigma_norm_pow
             (general_linear_group(finite_adele_ring(ring_of_integers l)))
             (ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg)) j
             (ring_matrix_map SND eb))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_ADELE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (l:B ring))
     (sigma_norm_pow (general_linear_group(adele_ring l))
        (ring_matrix_map (adele_transport (l,l) (sg:B->B))) j
        (ea:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)) /\
    ring_matrix (adele_ring l)
     (sigma_norm_pow (general_linear_group(adele_ring l))
        (ring_matrix_map (adele_transport (l,l) sg)) j
        (eb:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `ea:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`; `j:num`]
   ORBTC_ADELIC_PARTS_NORM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `eb:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`; `j:num`]
   ORBTC_ADELIC_PARTS_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[ORBTC_ADELIC_PARTS_TRACE_DET]);;

(* ------------------------------------------------------------------------- *)
(* THE ADELIC NORM THEOREM. For a cyclic extension l of k of prime degree    *)
(* with generator sg (and infinite places of one of the two kinds), c        *)
(* elliptic over k and d in GL2(l) with h c = y^-1 N(d) y: every e in GL2 of *)
(* the adeles of l whose twisted norm has the trace and the determinant of   *)
(* the twisted norm of (the principal adelic matrix of) d is twisted         *)
(* conjugate to d by an element of GL2 of the adeles of l. The infinite part *)
(* is ORBTC_ARCH_NORM_FIBRE, the finite part ORBTC_FINITE_NORM_FIBRE.        *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ADELIC_NORM_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    (e:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     cbd_arch_kind (k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree(k,l) h) d) y) /\
     e IN group_carrier(general_linear_group(adele_ring l)) /\
     ring_matrix_trace (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_trace (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg))
          (extension_degree(k,l) h) (ring_matrix_map (adele_map l) d)) /\
     ring_matrix_det (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg))
          (extension_degree(k,l) h) e) =
     ring_matrix_det (adele_ring l)
       (sigma_norm_pow (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_transport (l,l) sg))
          (extension_degree(k,l) h) (ring_matrix_map (adele_map l) d))
     ==> ?x. x IN group_carrier(general_linear_group(adele_ring l)) /\
             e = group_mul (general_linear_group(adele_ring l))
                   (group_inv (general_linear_group(adele_ring l)) x)
                   (group_mul (general_linear_group(adele_ring l))
                      (ring_matrix_map (adele_map l) d)
                      (ring_matrix_map (adele_transport (l,l) sg) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] ORBTC_RATIONAL_FINITE) THEN
  ASM_REWRITE_TAC[GSYM ORBTC_MATRIX_MAP_SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_ADELE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The infinite and the finite parts of e and of the matrix of d. *)
  MP_TAC(ISPECL
   [`infinite_adele_ring (l:B ring)`;
    `finite_adele_ring(ring_of_integers (l:B ring))`;
    `e:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_PROD_RING)) THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (l:B ring)`;
    `finite_adele_ring(ring_of_integers (l:B ring))`;
    `ring_matrix_map (adele_map l) (d:B^2^2)`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_PROD_RING)) THEN
  REWRITE_TAC[GSYM adele_ring] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `e:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `ring_matrix_map (adele_map l) (d:B^2^2)`;
    `extension_degree(k,l) (h:A->B)`]
   ORBTC_ADELIC_PARTS_NORM_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The conjugator over the infinite adeles. *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `ring_matrix_map FST (ring_matrix_map (adele_map l) (d:B^2^2)):
     ((B->complex)->complex)^2^2`;
    `ring_matrix_map FST
      (e:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2):
     ((B->complex)->complex)^2^2`]
   ORBTC_ARCH_NORM_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ORBTC_RATIONAL_INFINITE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `c:A^2^2`; `y:B^2^2`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((B->complex)->complex)^2^2`
    STRIP_ASSUME_TAC) THEN
  (* The conjugator over the finite adeles. *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`;
    `ring_matrix_map SND
      (e:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2):
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   ORBTC_FINITE_NORM_FIBRE) THEN
  REWRITE_TAC[GSYM ORBTC_MATRIX_MAP_SND] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `v:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
   STRIP_ASSUME_TAC) THEN
  (* The two conjugators glued. *)
  SUBGOAL_THEN
   `?x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
      ring_matrix_map FST x = u /\ ring_matrix_map SND x = v`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `(lambda i j.
        ((u:((B->complex)->complex)^2^2)$i$j,
         (v:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)$i$j)):
      (((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
    REWRITE_TAC[RING_MATRIX_MAP_FST_SND_LAMBDA];
    ALL_TAC] THEN
  EXISTS_TAC
   `x:(((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_transport (l,l) (sg:B->B))
     (x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC
   [MATCH_MP GROUP_HOMOMORPHISM_MUL
     (CONJUNCT1(ISPEC `l:B ring` ORBTC_ADELIC_PARTS_HOM));
    MATCH_MP GROUP_HOMOMORPHISM_INV
     (CONJUNCT1(ISPEC `l:B ring` ORBTC_ADELIC_PARTS_HOM));
    MATCH_MP GROUP_HOMOMORPHISM_MUL
     (CONJUNCT2(ISPEC `l:B ring` ORBTC_ADELIC_PARTS_HOM));
    MATCH_MP GROUP_HOMOMORPHISM_INV
     (CONJUNCT2(ISPEC `l:B ring` ORBTC_ADELIC_PARTS_HOM));
    GROUP_MUL; GROUP_INV; ORBTC_ADELIC_PARTS_TRANSPORT]);;

(* ------------------------------------------------------------------------- *)
(* The Galois twist of GL2 of the adeles of l has period the degree of l     *)
(* over k (SIGMA_ADELIC_ACT_ONE, SIGMA_ADELIC_ACT_MUL of sigmaadelic.ml).    *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ADELE_TWIST_ITER = prove
 (`!(l:B ring) (sg:B->B)
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) j.
     number_field l /\ ring_automorphism l sg /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> ITER j (ring_matrix_map (adele_transport (l,l) sg)) x =
         ring_matrix_map (adele_transport (l,l) (ITER j sg)) x`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `ITER 0 (sg:B->B) = I` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER; I_THM]; ALL_TAC] THEN
    REWRITE_TAC[ITER; GSYM sigma_adelic_act] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SIGMA_ADELIC_ACT_ONE THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ITER (SUC j) (sg:B->B) = sg o ITER j sg` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ITER; GSYM sigma_adelic_act] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SIGMA_ADELIC_ACT_MUL THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_ITER]]);;

let ORBTC_ADELE_TWIST_ITER_DEGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     number_field l /\ finite_extension(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> ITER (extension_degree(k,l) h)
           (ring_matrix_map (adele_transport (l,l) sg)) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `sg:B->B`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `extension_degree(k,l) (h:A->B)`] ORBTC_ADELE_TWIST_ITER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`]
    GALOIS_GROUP_ITER_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM sigma_adelic_act] THEN
  MATCH_MP_TAC SIGMA_ADELIC_ACT_ONE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted norm of a twisted conjugate x^-1 m s(x) is the conjugate      *)
(* x^-1 N(m) x of the twisted norm: same trace and determinant.              *)
(* ------------------------------------------------------------------------- *)

let ORBTC_TWISTED_CLASS_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (m:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     number_field l /\ finite_extension(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     m IN group_carrier(general_linear_group(adele_ring l)) /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> ring_matrix_trace (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg))
              (extension_degree(k,l) h)
              (group_mul (general_linear_group(adele_ring l))
                 (group_inv (general_linear_group(adele_ring l)) x)
                 (group_mul (general_linear_group(adele_ring l)) m
                    (ring_matrix_map (adele_transport (l,l) sg) x)))) =
         ring_matrix_trace (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg))
              (extension_degree(k,l) h) m) /\
         ring_matrix_det (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg))
              (extension_degree(k,l) h)
              (group_mul (general_linear_group(adele_ring l))
                 (group_inv (general_linear_group(adele_ring l)) x)
                 (group_mul (general_linear_group(adele_ring l)) m
                    (ring_matrix_map (adele_transport (l,l) sg) x)))) =
         ring_matrix_det (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg))
              (extension_degree(k,l) h) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_ADELE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (l:B ring)):
     ((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group`;
    `ring_matrix_map (adele_transport (l,l) (sg:B->B)):
     (((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->
     (((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `extension_degree(k,l) (h:A->B)`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `m:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
   SIGMA_NORM_POW_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
   ORBTC_ADELE_TWIST_ITER_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CBDALG_GL_CONJUGATE_TRACE_DET THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles of l is a topological group, and the twisted norm maps  *)
(* are continuous on it.                                                     *)
(* ------------------------------------------------------------------------- *)

let ORBTC_ADELE_GL_TOPOLOGICAL_GROUP = prove
 (`!(l:B ring).
     number_field l
     ==> topological_group
          (general_linear_group(adele_ring l):
           ((((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group)
          (general_linear_topology (adele_ring l) (adele_topology l))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[]);;

let ORBTC_ADELIC_NORM_CONTINUOUS = prove
 (`!(l:B ring) (sg:B->B) j.
     number_field l /\ ring_automorphism l sg
     ==> continuous_map
          (general_linear_topology (adele_ring l) (adele_topology l),
           general_linear_topology (adele_ring l) (adele_topology l))
          (\e:(((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
             sigma_norm_pow (general_linear_group(adele_ring l))
               (ring_matrix_map (adele_transport (l,l) sg)) j e)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ORBTC_ADELE_GL_TOPOLOGICAL_GROUP) THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] CONTINUOUS_SIGMA_ADELIC_ACT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sigma_adelic_act l (sg:B->B) =
    ring_matrix_map (adele_transport (l,l) sg)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; DISCH_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[sigma_norm_pow] THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                GROUP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
    SUBGOAL_THEN
     `(\e:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
         ring_matrix_map (adele_transport (l,l) (sg:B->B))
          (sigma_norm_pow (general_linear_group(adele_ring l))
             (ring_matrix_map (adele_transport (l,l) sg)) j e)) =
      ring_matrix_map (adele_transport (l,l) sg) o
      (\e. sigma_norm_pow (general_linear_group(adele_ring l))
             (ring_matrix_map (adele_transport (l,l) sg)) j e)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (l:B ring)) (adele_topology l):
      ((((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology` THEN
    ASM_REWRITE_TAC[]]);;

(* The set of the elements whose twisted norm has given trace and            *)
(* determinant is closed.                                                    *)

let ORBTC_NORM_FIBRE_CLOSED = prove
 (`!(l:B ring) (sg:B->B) j
    (m:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     number_field l /\ ring_automorphism l sg
     ==> closed_in (general_linear_topology (adele_ring l) (adele_topology l))
          {e | (e:(((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
               group_carrier(general_linear_group(adele_ring l)) /\
               ring_matrix_trace (adele_ring l)
                 (sigma_norm_pow (general_linear_group(adele_ring l))
                    (ring_matrix_map (adele_transport (l,l) sg)) j e) =
               ring_matrix_trace (adele_ring l)
                 (sigma_norm_pow (general_linear_group(adele_ring l))
                    (ring_matrix_map (adele_transport (l,l) sg)) j m) /\
               ring_matrix_det (adele_ring l)
                 (sigma_norm_pow (general_linear_group(adele_ring l))
                    (ring_matrix_map (adele_transport (l,l) sg)) j e) =
               ring_matrix_det (adele_ring l)
                 (sigma_norm_pow (general_linear_group(adele_ring l))
                    (ring_matrix_map (adele_transport (l,l) sg)) j m)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `j:num`]
    ORBTC_ADELIC_NORM_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`adele_ring (l:B ring)`; `adele_topology (l:B ring)`]
    CBDALG_CONTINUOUS_MAP_GL2_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{e | (e:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
         group_carrier(general_linear_group(adele_ring l)) /\
         ring_matrix_trace (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) (sg:B->B))) j e) =
         ring_matrix_trace (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) j m) /\
         ring_matrix_det (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) j e) =
         ring_matrix_det (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) j m)} =
    {e | e IN topspace(general_linear_topology (adele_ring l)
                         (adele_topology l)) /\
         (ring_matrix_trace (adele_ring l) o
          (\e. sigma_norm_pow (general_linear_group(adele_ring l))
                 (ring_matrix_map (adele_transport (l,l) sg)) j e)) e IN
         {ring_matrix_trace (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) j
              (m:(((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))}}
    INTER
    {e | e IN topspace(general_linear_topology (adele_ring l)
                         (adele_topology l)) /\
         (ring_matrix_det (adele_ring l) o
          (\e. sigma_norm_pow (general_linear_group(adele_ring l))
                 (ring_matrix_map (adele_transport (l,l) sg)) j e)) e IN
         {ring_matrix_det (adele_ring l)
           (sigma_norm_pow (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) j m)}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING; o_THM;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `adele_topology (l:B ring)` THEN
  (CONJ_TAC THENL
    [GEN_REWRITE_TAC RAND_CONV [ETA_AX] THEN
     MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
     EXISTS_TAC
      `general_linear_topology (adele_ring (l:B ring)) (adele_topology l):
       ((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology` THEN
     ASM_REWRITE_TAC[];
     MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN
     ASM_SIMP_TAC[HAUSDORFF_SPACE_ADELE_TOPOLOGY] THEN
     FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
       GEN_REWRITE_RULE I [topological_ring]) THEN
     REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]]));;

(* Cancellation of a factor and its inverse (GROUP_MUL_INV_CANCEL_LEFT of    *)
(* FLT/liftfunctor.ml, which is not loaded here).                            *)

let ORBTC_GROUP_CANCEL = prove
 (`!(G:A group) x y.
     x IN group_carrier G /\ y IN group_carrier G
     ==> group_mul G (group_inv G x) (group_mul G x y) = y /\
         group_mul G x (group_mul G (group_inv G x) y) = y`,
  SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV;
           GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* THE TWISTED CONJUGACY CLASS IS CLOSED. For w a unit of the adeles of l    *)
(* (W its scalar matrix, central) the twisted class of W times the principal *)
(* adelic matrix of d is the set of the e with W^-1 e in the norm fibre of   *)
(* d (the adelic norm theorem and ORBTC_TWISTED_CLASS_NORM): the preimage of *)
(* a closed set under a translation.                                         *)
(* ------------------------------------------------------------------------- *)

let ORBTC_TWISTED_CLASS_CLOSED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    w.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     cbd_arch_kind (k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree(k,l) h) d) y) /\
     ring_unit (adele_ring l) w
     ==> closed_in (general_linear_topology (adele_ring l) (adele_topology l))
          (IMAGE
            (\x:(((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
               group_mul (general_linear_group(adele_ring l))
                 (group_inv (general_linear_group(adele_ring l)) x)
                 (group_mul (general_linear_group(adele_ring l))
                    (group_mul (general_linear_group(adele_ring l))
                       (ring_matrix_scalar (adele_ring l) w)
                       (ring_matrix_map (adele_map l) d))
                    (ring_matrix_map (adele_transport (l,l) sg) x)))
            (group_carrier(general_linear_group(adele_ring l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] ORBTC_RATIONAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_ADELE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` ORBTC_ADELE_GL_TOPOLOGICAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`;
    `w:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_SCALAR_CENTRAL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cen")) THEN
  (* The central factor moves out of the twisted conjugates. *)
  SUBGOAL_THEN
   `!x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
       x IN group_carrier(general_linear_group(adele_ring l))
       ==> group_mul (general_linear_group(adele_ring l))
             (group_inv (general_linear_group(adele_ring l)) x)
             (group_mul (general_linear_group(adele_ring l))
                (group_mul (general_linear_group(adele_ring l))
                   (ring_matrix_scalar (adele_ring l) w)
                   (ring_matrix_map (adele_map l) (d:B^2^2)))
                (ring_matrix_map (adele_transport (l,l) (sg:B->B)) x)) =
           group_mul (general_linear_group(adele_ring l))
             (ring_matrix_scalar (adele_ring l) w)
             (group_mul (general_linear_group(adele_ring l))
                (group_inv (general_linear_group(adele_ring l)) x)
                (group_mul (general_linear_group(adele_ring l))
                   (ring_matrix_map (adele_map l) d)
                   (ring_matrix_map (adele_transport (l,l) sg) x)))`
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC
     `x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
    DISCH_TAC THEN MATCH_MP_TAC GROUP_TWISTED_CONJ_CENTRAL_MUL THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "cen" (K ALL_TAC)] THEN
  (* The class is the preimage of the norm fibre under e |-> W^-1 e. *)
  MATCH_MP_TAC(MESON[]
   `!top (u:A->bool) v. u = v /\ closed_in top v ==> closed_in top u`) THEN
  EXISTS_TAC
   `{e | e IN topspace(general_linear_topology (adele_ring (l:B ring))
                         (adele_topology l)) /\
         (\e. group_mul (general_linear_group(adele_ring l))
                (group_inv (general_linear_group(adele_ring l))
                   (ring_matrix_scalar (adele_ring l) w)) e) e IN
         {e | (e:(((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
              group_carrier(general_linear_group(adele_ring l)) /\
              ring_matrix_trace (adele_ring l)
                (sigma_norm_pow (general_linear_group(adele_ring l))
                   (ring_matrix_map (adele_transport (l,l) (sg:B->B)))
                   (extension_degree(k,l) (h:A->B)) e) =
              ring_matrix_trace (adele_ring l)
                (sigma_norm_pow (general_linear_group(adele_ring l))
                   (ring_matrix_map (adele_transport (l,l) sg))
                   (extension_degree(k,l) h)
                   (ring_matrix_map (adele_map l) (d:B^2^2))) /\
              ring_matrix_det (adele_ring l)
                (sigma_norm_pow (general_linear_group(adele_ring l))
                   (ring_matrix_map (adele_transport (l,l) sg))
                   (extension_degree(k,l) h) e) =
              ring_matrix_det (adele_ring l)
                (sigma_norm_pow (general_linear_group(adele_ring l))
                   (ring_matrix_map (adele_transport (l,l) sg))
                   (extension_degree(k,l) h)
                   (ring_matrix_map (adele_map l) d))}}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (l:B ring)) (adele_topology l):
      ((((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISJ2_TAC THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ORBTC_NORM_FIBRE_CLOSED THEN ASM_REWRITE_TAC[]]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC
   `e:(((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  EQ_TAC THENL
   [(* A twisted conjugate lies in the preimage of the fibre. *)
    DISCH_THEN(X_CHOOSE_THEN
     `x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_transport (l,l) (sg:B->B))
       (x:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring l))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "tw" (MP_TAC o SPEC
     `x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring l))
        (group_inv (general_linear_group(adele_ring l))
          (x:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))
        (group_mul (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_map l) (d:B^2^2))
           (ring_matrix_map (adele_transport (l,l) (sg:B->B)) x)) IN
      group_carrier(general_linear_group(adele_ring l))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (l:B ring)):
       ((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group`;
      `ring_matrix_scalar (adele_ring (l:B ring)) w:
       (((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
      `group_mul (general_linear_group(adele_ring l))
        (group_inv (general_linear_group(adele_ring l))
          (x:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))
        (group_mul (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_map l) (d:B^2^2))
           (ring_matrix_map (adele_transport (l,l) (sg:B->B)) x))`]
     ORBTC_GROUP_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MATCH_MP_TAC ORBTC_TWISTED_CLASS_NORM THEN ASM_REWRITE_TAC[];
    (* An element of the preimage of the fibre is a twisted conjugate:  *)
    (* the adelic norm theorem at W^-1 e.                               *)
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
      `y:B^2^2`;
      `group_mul (general_linear_group(adele_ring l))
        (group_inv (general_linear_group(adele_ring l))
           (ring_matrix_scalar (adele_ring (l:B ring)) w))
        (e:(((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)`]
     ORBTC_ADELIC_NORM_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
    EXISTS_TAC
     `x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "tw" (MP_TAC o SPEC
     `x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (l:B ring)):
       ((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group`;
      `ring_matrix_scalar (adele_ring (l:B ring)) w:
       (((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
      `e:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
     ORBTC_GROUP_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* ORB_TWISTED_COMPACT: compactness of twisted conjugation on GL2 of the     *)
(* adeles of l modulo the twisted centralizer of w times the principal       *)
(* adelic matrix of d. The general theorem on closed twisted orbits          *)
(* (CBDALG_TWISTED_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT) applied to GL2 of the *)
(* adeles, whose twisted class of w d is closed (ORBTC_TWISTED_CLASS_        *)
(* CLOSED).                                                                  *)
(* ------------------------------------------------------------------------- *)

let ORB_TWISTED_COMPACT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) w cs.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d /\
     ring_unit (adele_ring l) w /\
     compact_in
      (general_linear_topology (adele_ring l) (adele_topology l):
       ((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology) cs
     ==> ?ds. compact_in
               (general_linear_topology (adele_ring l) (adele_topology l):
                ((((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
                topology) ds /\
              !x. x IN group_carrier(general_linear_group(adele_ring l)) /\
                  group_mul (general_linear_group(adele_ring l))
                    (group_inv (general_linear_group(adele_ring l)) x)
                    (group_mul (general_linear_group(adele_ring l))
                       (ring_matrix_mul (adele_ring l)
                          (ring_matrix_scalar (adele_ring l) w)
                          (ring_matrix_map (adele_map l) d))
                       (ring_matrix_map (adele_transport (l,l) sg) x)) IN cs
                  ==> ?t y.
                        t IN
                        {t | t IN group_carrier
                                   (general_linear_group(adele_ring l)) /\
                             group_mul (general_linear_group(adele_ring l))
                               (group_mul (general_linear_group(adele_ring l))
                                  t
                                  (ring_matrix_mul (adele_ring l)
                                     (ring_matrix_scalar (adele_ring l) w)
                                     (ring_matrix_map (adele_map l) d)))
                               (group_inv (general_linear_group(adele_ring l))
                                  (ring_matrix_map (adele_transport (l,l) sg)
                                     t)) =
                             ring_matrix_mul (adele_ring l)
                               (ring_matrix_scalar (adele_ring l) w)
                               (ring_matrix_map (adele_map l) d)} /\
                        y IN ds /\
                        x = group_mul (general_linear_group(adele_ring l))
                              t y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension; is_norm_rep] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_SG_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group l) (ring_matrix_map (sg:B->B))
      (extension_degree(k,l) (h:A->B)) (d:B^2^2) IN
    group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The norm relation of is_norm_rep in the form used here. *)
  SUBGOAL_THEN
   `ring_matrix_map (h:A->B) (c:A^2^2) =
    group_mul (general_linear_group l)
      (group_inv (general_linear_group l) (p:B^2^2))
      (group_mul (general_linear_group l)
         (sigma_norm_pow (general_linear_group l) (ring_matrix_map (sg:B->B))
            (extension_degree(k,l) h) d) p)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> rand(concl th) = `ring_matrix_map (h:A->B) (c:A^2^2)`) o
      check (is_eq o concl)) THEN
    REWRITE_TAC
     [GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] ORBTC_RATIONAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBTC_ADELE_TRANSPORT_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` ORBTC_ADELE_GL_TOPOLOGICAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` (INST_TYPE [`:2`,`:N`]
    HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY)) THEN
  MP_TAC(ISPEC `l:B ring` (INST_TYPE [`:2`,`:N`]
    LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY)) THEN
  MP_TAC(ISPEC `l:B ring` (INST_TYPE [`:2`,`:N`]
    SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] CONTINUOUS_SIGMA_ADELIC_ACT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sigma_adelic_act l (sg:B->B) =
    ring_matrix_map (adele_transport (l,l) sg)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring l))
      (ring_matrix_scalar (adele_ring l) w)
      (ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)) IN
    group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  (* The twisted class is closed. *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `p:B^2^2`;
    `w:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   ORBTC_TWISTED_CLASS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* The general theorem on closed twisted orbits. *)
  MP_TAC(REWRITE_RULE[twisted_centralizer] (ISPECL
   [`general_linear_group(adele_ring (l:B ring)):
     ((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring (l:B ring)) (adele_topology l):
     ((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology`;
    `ring_matrix_map (adele_transport (l,l) (sg:B->B)):
     (((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->
     (((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `group_mul (general_linear_group(adele_ring l))
      (ring_matrix_scalar (adele_ring l) w)
      (ring_matrix_map (adele_map (l:B ring)) (d:B^2^2))`;
    `cs:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool`]
   CBDALG_TWISTED_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

the_interface := cbd_orb_twisted_compact_saved_interface;;
type_invention_error := cbd_orb_twisted_compact_saved_tie;;
