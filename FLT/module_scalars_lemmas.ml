(* ========================================================================= *)
(* Finitely generated modules under a change of scalars: along a ring        *)
(* homomorphism, and down a ring epimorphism whose kernel kills the module.  *)
(*                                                                           *)
(*   FINITELY_GENERATED_MODULE_EXTEND_SCALARS                                *)
(*     for a ring homomorphism h : r -> t, a module over t that is           *)
(*     finitely generated over r through h is finitely generated over t;     *)
(*   MODULE_RING_EPIMORPHISM_KILLED_DESCENT                                  *)
(*     a module over r that is killed by the kernel of a ring                *)
(*     epimorphism h : r -> s is a module over s by any lift, and            *)
(*     finitely generated over s when it is over r.                          *)
(*                                                                           *)
(* The same lemmas stand under the same names in the files on sheaves of     *)
(* modules where they were first proved (FLT/omodulefree.ml and              *)
(* FLT/omodulefreebase2.ml); this file gives them to users that need no      *)
(* schemes. It needs Library/modules.ml and the restriction of scalars of    *)
(* FLT/restrictscalars.ml.                                                   *)
(* ========================================================================= *)

let module_scalars_lemmas_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/modules.ml";;
needs "FLT/restrictscalars.ml";;

let module_scalars_lemmas_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite generation over r through h gives finite generation over t.        *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_MODULE_EXTEND_SCALARS = prove
 (`!(r:A ring) (t:C ring) (h:A->C) (G:B group) (e:C->B->B).
        ring_homomorphism(r,t) h /\ module t (G,e) /\
        finitely_generated_module r (restrict_scalars h (G,e))
        ==> finitely_generated_module t (G,e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[restrict_scalars; finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `h:A->C`; `(G:B group,e:C->B->B)`;
                   `module_span (t:C ring) (G:B group,e:C->B->B) s`]
      RESTRICT_SCALARS_SUBMODULE) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; restrict_scalars];
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (g:B->bool) INTER s SUBSET t`) THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUPERSET]]);;

(* A module over r killed by the kernel of a ring epimorphism h : r -> s     *)
(* is a module over s by any lift, and finitely generated over s when it     *)
(* is over r. Local step span_cong.                                          *)
let MODULE_RING_EPIMORPHISM_KILLED_DESCENT = prove
 (`!r s (h:A->C) (G:B group) (e:A->B->B).
        ring_epimorphism(r,s) h /\ module r (G,e) /\
        (!a x. a IN ring_carrier r /\ h a = ring_0 s /\ x IN group_carrier G
               ==> e a x = group_id G)
        ==> (!a x. a IN ring_carrier r /\ x IN group_carrier G
                   ==> e (@a'. a' IN ring_carrier r /\ h a' = h a) x = e a x) /\
            module s (G,\b. e (@a. a IN ring_carrier r /\ h a = b)) /\
            (finitely_generated_module r (G,e)
             ==> finitely_generated_module s
                   (G,\b. e (@a. a IN ring_carrier r /\ h a = b)))`,
  let span_cong = prove
   (`!r G (e:A->B->B) e'.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G ==> e a x = e' a x)
        ==> module_span r (G,e) = module_span r (G,e')`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `s:B->bool` THEN REWRITE_TAC[module_span] THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; submodule] THEN
    X_GEN_TAC `t:B->bool` THEN
    ASM_CASES_TAC `(t:B->bool) subgroup_of G` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_MESON_TAC[SUBSET]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier s
        ==> (@a. a IN ring_carrier r /\ (h:A->C) a = b) IN ring_carrier r /\
            h (@a. a IN ring_carrier r /\ h a = b) = b`
  (LABEL_TAC "sel") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a a' x. a IN ring_carrier r /\ a' IN ring_carrier r /\
             (h:A->C) a = h a' /\ x IN group_carrier G
             ==> (e:A->B->B) a x = e a' x`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SUB_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `a':A`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:A->B->B) (ring_sub r a a') x = group_id G` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `a':A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUB_REFL THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN group_carrier G
          ==> (e:A->B->B) (@a'. a' IN ring_carrier r /\ (h:A->C) a' = h a) x =
              e a x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->C) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "eq" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module s (G,\b. (e:A->B->B) (@a. a IN ring_carrier r /\ (h:A->C) a = b))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
    REWRITE_TAC[module_def] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:C`; `b:C`; `x:B`] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `(e:A->B->B) (ring_add r (@c. c IN ring_carrier r /\ (h:A->C) c = a)
                       (@c. c IN ring_carrier r /\ h c = b)) x` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      USE_THEN "eq" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_ADD; RING_ADD];
      MAP_EVERY X_GEN_TAC [`a:C`; `b:C`; `x:B`] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `(e:A->B->B) (ring_mul r (@c. c IN ring_carrier r /\ (h:A->C) c = a)
                       (@c. c IN ring_carrier r /\ h c = b)) x` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      USE_THEN "eq" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_MUL; RING_MUL];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_1 r) x` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      USE_THEN "eq" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_1; RING_1]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`]
    FINITELY_GENERATED_MODULE_EXTEND_SCALARS) THEN
  ASM_REWRITE_TAC[restrict_scalars] THEN
  UNDISCH_TAC `finitely_generated_module r (G:B group,(e:A->B->B))` THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_THM_TAC THEN MATCH_MP_TAC span_cong THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

the_interface := module_scalars_lemmas_saved_interface;;
type_invention_error := module_scalars_lemmas_saved_tie;;
