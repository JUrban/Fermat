(* ========================================================================= *)
(* Powers on corners. Let B be a finite algebra over O through h, mo a       *)
(* maximal ideal of O, (e,m) an idempotent splitting of B and b an element   *)
(* of m i. Then for every k some power of b maps the corner of e i of any    *)
(* B-module V, a module over O through h, into mo^k V. The file needs        *)
(* FLT/iharatopnil.ml.                                                       *)
(*                                                                           *)
(*   IHARA_POW_MUL_IDEMPOTENT and                                            *)
(*   IHARA_EXISTS_POW_MUL_CORNER_IN_EXTENDED_IDEAL_POW: in the ring.         *)
(*                                                                           *)
(*   IHARA_EXISTS_POW_SMUL_CORNER_IN_MODULE_IDEAL_POW: the main statement.   *)
(* ========================================================================= *)

needs "FLT/iharatopnil.ml";;

(* ------------------------------------------------------------------------- *)
(* In the ring. For an idempotent e, (b e)^n e = b^n e                       *)
(* (IHARA_POW_MUL_IDEMPOTENT). Some b^d e i lies in the extension of mo^k to *)
(* B (IHARA_EXISTS_POW_MUL_CORNER_IN_EXTENDED_IDEAL_POW): b e i lies in      *)
(* every prime p containing the extension of mo, since such a p contracts to *)
(* mo, is maximal (MAXIMAL_IDEAL_INTEGRAL_EXTENSION, B being integral over   *)
(* O), hence is some m j, and b lies in m i while e i lies in m j for j      *)
(* other than i; so (b e i)^d lies in that extension for some d              *)
(* (IN_RADICAL_PRIME_IDEALS), and b^(d k) e i = (b e i)^(d k) e i lies in    *)
(* its k-th power, the extension of mo^k (IDEAL_POW_HOMOMORPHIC_IMAGE).      *)
(* ------------------------------------------------------------------------- *)

let IHARA_POW_MUL_IDEMPOTENT = prove
 (`!(B:A ring) b e n.
        b IN ring_carrier B /\ e IN ring_carrier B /\ ring_mul B e e = e
        ==> ring_mul B (ring_pow B (ring_mul B b e) n) e =
            ring_mul B (ring_pow B b n) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul B b (e:A) IN ring_carrier B` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
  UNDISCH_TAC
   `ring_mul B (ring_pow B (ring_mul B b e) n) e =
    ring_mul B (ring_pow B b n) (e:A)` THEN
  MP_TAC(ISPECL [`B:A ring`; `ring_mul B b (e:A)`; `n:num`] RING_POW) THEN
  MP_TAC(ISPECL [`B:A ring`; `b:A`; `n:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_mul B e e = (e:A)` THEN
  UNDISCH_TAC `(b:A) IN ring_carrier B` THEN
  UNDISCH_TAC `(e:A) IN ring_carrier B` THEN
  SPEC_TAC(`ring_pow B (ring_mul B b e) n:A`,`y:A`) THEN
  SPEC_TAC(`ring_pow B (b:A) n`,`z:A`) THEN
  CONV_TAC RING_RULE);;

let IHARA_EXISTS_POW_MUL_CORNER_IN_EXTENDED_IDEAL_POW = prove
 (`!(r:R ring) mo (B:A ring) h n e m i b k.
        maximal_ideal r mo /\ finite_algebra (r,B) h /\
        ihara_idempotent_splitting B n e m /\ i < n /\ b IN m i
        ==> ?d. ring_mul B (ring_pow B b d) (e i) IN
                ideal_generated B (IMAGE h (ideal_pow r mo k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[finite_algebra]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ihara_idempotent_splitting] o
    check (fun th -> concl th =
      `ihara_idempotent_splitting (B:A ring) n (e:num->A) (m:num->A->bool)`))
  THEN
  SUBGOAL_THEN
   `(e:num->A) i IN ring_carrier B /\ ring_mul B (e i) (e i) = e i /\
    maximal_ideal B ((m:num->A->bool) i)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(mo:R->bool) SUBSET ring_carrier r /\ (b:A) IN ring_carrier B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MAXIMAL_IDEAL_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`B:A ring`; `(m:num->A->bool) i`]
        MAXIMAL_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `x = ring_mul B b ((e:num->A) i)` THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier B` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated B (IMAGE (h:R->A) mo)` THEN
  SUBGOAL_THEN `ring_ideal B (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN radical B J` MP_TAC THENL
   [ASM_SIMP_TAC[IN_RADICAL_PRIME_IDEALS] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal r {a | a IN ring_carrier r /\ (h:R->A) a IN p}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `B:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(mo:R->bool) SUBSET {a | a IN ring_carrier r /\ (h:R->A) a IN p}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:R` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(a:R) IN ring_carrier r` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `(mo:R->bool) SUBSET ring_carrier r`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(J:A->bool) SUBSET p`)) THEN
      EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:R` THEN
        DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `(mo:R->bool) SUBSET ring_carrier r`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier r /\ (h:R->A) a IN p} = mo`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[maximal_ideal] o
        check (fun th -> concl th = `maximal_ideal (r:R ring) mo`)) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC
       `{a | a IN ring_carrier r /\ (h:R->A) a IN p}`) THEN
      ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL; PSUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `maximal_ideal B (p:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `B:A ring`; `h:R->A`; `p:A->bool`]
        MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `(m:num->A->bool) j = p`)) THEN
    EXPAND_TAC "x" THEN ASM_CASES_TAC `i:num = j` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  REWRITE_TAC[radical; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `d * k:num` THEN
  MP_TAC(ISPECL [`r:R ring`; `B:A ring`; `h:R->A`; `mo:R->bool`; `k:num`]
    IDEAL_POW_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul B (ring_pow B b (d * k)) ((e:num->A) i) =
    ring_mul B (ring_pow B (ring_pow B x d) k) (e i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN EXPAND_TAC "x" THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC IHARA_POW_MUL_IDEMPOTENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statement (IHARA_EXISTS_POW_SMUL_CORNER_IN_MODULE_IDEAL_POW). An *)
(* element v = e i v' of the corner has b^d v = (b^d e i) v', which lies in  *)
(* mo^k V by MODULE_SMUL_IN_MODULE_IDEAL_PRODUCT_OF_IN_EXTENDED_IDEAL. Here  *)
(* mo is any maximal ideal of O.                                             *)
(* ------------------------------------------------------------------------- *)

let IHARA_EXISTS_POW_SMUL_CORNER_IN_MODULE_IDEAL_POW = prove
 (`!(r:R ring) mo (B:A ring) h n e m i b (V:M group) so sb k.
        maximal_ideal r mo /\ finite_algebra (r,B) h /\
        ihara_idempotent_splitting B n e m /\ i < n /\ b IN m i /\
        module r (V,so) /\ module B (V,sb) /\
        (!c x. c IN ring_carrier r /\ x IN group_carrier V
               ==> sb (h c) x = so c x)
        ==> ?d. !v. v IN ihara_corner_submodule (V,sb) (e i)
                    ==> sb (ring_pow B b d) v IN
                        module_ideal_pow r (V,so) mo k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[finite_algebra]) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier B /\ (e:num->A) i IN ring_carrier B`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ihara_idempotent_splitting] o
      check (fun th -> concl th =
        `ihara_idempotent_splitting (B:A ring) n (e:num->A)
           (m:num->A->bool)`)) THEN
    SUBGOAL_THEN `maximal_ideal B ((m:num->A->bool) i)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`B:A ring`; `(m:num->A->bool) i`]
        MAXIMAL_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `mo:R->bool`; `B:A ring`; `h:R->A`; `n:num`;
                 `e:num->A`; `m:num->A->bool`; `i:num`; `b:A`; `k:num`]
    IHARA_EXISTS_POW_MUL_CORNER_IN_EXTENDED_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ihara_corner_submodule; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `v:M` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(sb:A->M->M) (ring_pow B b d) (sb ((e:num->A) i) v) =
    sb (ring_mul B (ring_pow B b d) (e i)) v`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME
     `module (B:A ring) (V:M group,sb)`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[module_ideal_pow; FST] THEN
  MATCH_MP_TAC MODULE_SMUL_IN_MODULE_IDEAL_PRODUCT_OF_IN_EXTENDED_IDEAL THEN
  MAP_EVERY EXISTS_TAC [`B:A ring`; `h:R->A`] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]);;
