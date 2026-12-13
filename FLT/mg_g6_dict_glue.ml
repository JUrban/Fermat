(* ========================================================================= *)
(* Torsion line bundles on a two-chart model: the units of the two charts    *)
(* agree modulo p on the overlap.                                            *)
(*                                                                           *)
(* The setting is the datum of FLT/mg_lift_bundle1.ml (a field f over        *)
(* r through h, p = h pu, charts a1, a2 with overlap a12, j in a1, w in a2,  *)
(* j w = 1). Let l be a bundle and (g1,g1',g2,g2') a trivialization modulo p *)
(* of its n-th power, n a unit of r. LIFT_BUNDLE_CORE_ALT gives a bundle q   *)
(* with a trivialization (t1,t1',t2,t2') modulo p and s <> 0 with            *)
(* q1^n = s l1'^n and q2^n = s l2'^n.                                        *)
(*                                                                           *)
(* LIFT_TRIV_POWER_DIFF: t1^n - t2^n = p z with j^k z in q1^n for some k     *)
(* (induction on n from t1 - t2 = p zq, j^kq zq in q1, and j^k2 t2 in q1).   *)
(* LIFT_TORSION_UNIT_GLUE: if t1^n = s u and t2^n = s u', then               *)
(* u g1 - u' g2 = p z with z in a12: (u - u') g1 by the difference of the    *)
(* powers and the cancellation of s, u' (g1 - g2) by the trivialization.     *)
(* LIFT_TORSION_UNIT: all together: the functions u, u' with t1^n = s u,     *)
(* t2^n = s u', the elements a = u g1 of a1 and a' = u' g2 of a2, units      *)
(* modulo p on their charts (CHART_TORSION_UNIT), with a - a' in p a12: a    *)
(* unit of the ring of functions of the special fibre.                       *)
(*                                                                           *)
(* The file needs FLT/mg_g6_dict_unit.ml.                                    *)
(* ========================================================================= *)

let mg_g6_dict_glue_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_unit.ml";;
type_invention_error := mg_g6_dict_glue_saved_tie;;

let mg_g6_dict_glue_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The difference of the powers of the two generators.            *)
(* ========================================================================= *)

let LIFT_TRIV_POWER_DIFF = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 q1 q1' q2 q2' t1 t1' t2 t2'.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (q1,q1',q2,q2') /\
        lift_triv f (h pu) j (a1,a2) (q1,q1',q2,q2') (t1,t1',t2,t2')
        ==> !m. ?z k. z IN ring_carrier f /\
                      ring_mul f (ring_pow f j k) z IN
                      ring_span (r,f) h (ring_setpow f q1 (SUC m)) /\
                      ring_sub f (ring_pow f t1 (SUC m))
                                 (ring_pow f t2 (SUC m)) =
                      ring_mul f (h pu) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LFT_SETUP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lift_triv]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN `zq:B` (X_CHOOSE_THEN `kq:num`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "TQ"))))))))))) THEN
  LFT_BUNDLE_TAC THEN
  SUBGOAL_THEN
   `?k2. ring_mul f (ring_pow f j k2) t2 IN (q1:B->bool)`
  (X_CHOOSE_TAC `k2:num`) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`zq:B`; `kq:num`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_setpow; ring_setmul; IN_ELIM_THM; IN_SING] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_mul f (ring_pow f j kq) zq:B`; `ring_1 f:B`] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_MUL_RID THEN LFT_MEM_TAC;
        LFT_MEM_TAC];
      REWRITE_TAC[ring_pow] THEN LFT_RING_LABELS ["TQ"] []];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z0:B` (X_CHOOSE_THEN `k0:num`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IH")))) o
    check (is_exists o concl)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add f (ring_mul f t1 z0)
                (ring_mul f zq (ring_pow f t2 (SUC m))):B`;
    `k0 + (kq + k2 * SUC m)`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    ALL_TAC;
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [CONJUNCT2 ring_pow] THEN
    LFT_RING_LABELS ["IH"; "TQ"] []] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f j (k0 + (kq + k2 * SUC m)))
      (ring_add f (ring_mul f t1 z0)
                  (ring_mul f zq (ring_pow f t2 (SUC m)))) =
    ring_add f
     (ring_mul f (ring_pow f j (kq + k2 * SUC m))
        (ring_mul f t1 (ring_mul f (ring_pow f j k0) z0)))
     (ring_mul f (ring_pow f j k0)
        (ring_mul f (ring_mul f (ring_pow f j kq) zq)
           (ring_pow f (ring_mul f (ring_pow f j k2) t2) (SUC m)))):B`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(t2:B) IN ring_carrier f` ASSUME_TAC THENL
     [LFT_MEM_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_POW; RING_POW_POW; RING_POW] THEN
    LFT_RING_WITH [];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_SPAN_SETPOW_IDEAL THEN EXISTS_TAC `a1:B->bool` THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC]) THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ring_setpow] THEN
  MATCH_MP_TAC RING_SPAN_SETMUL_LEFT THEN ASM_REWRITE_TAC[] THENL
   [LFT_MEM_TAC;
    CONJ_TAC THENL
     [LFT_MEM_TAC;
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW_IN_SETPOW THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC]]]);;

(* ========================================================================= *)
(* Section 2. The two units agree modulo p on the overlap.                   *)
(* ========================================================================= *)

let LIFT_TORSION_UNIT_GLUE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2'
    q1 q1' q2 q2' t1 t1' t2 t2' s u u' i.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        lift_bundle (r,f) h (j,w) (a1,a2) (q1,q1',q2,q2') /\
        lift_triv f (h pu) j (a1,a2) (q1,q1',q2,q2') (t1,t1',t2,t2') /\
        s IN ring_carrier f /\ ~(s = ring_0 f) /\
        ring_span (r,f) h (ring_setpow f q1 (SUC i)) =
        {ring_mul f s x | x | x IN n1'} /\
        u IN n1' /\ ring_pow f t1 (SUC i) = ring_mul f s u /\
        u' IN n2' /\ ring_pow f t2 (SUC i) = ring_mul f s u'
        ==> ?z. z IN a12 /\
                ring_sub f (ring_mul f u g1) (ring_mul f u' g2) =
                ring_mul f (h pu) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nt") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "qt") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "e1")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "E2")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E2'")))))))))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `q1:B->bool`; `q1':B->bool`;
    `q2:B->bool`; `q2':B->bool`; `t1:B`; `t1':B`; `t2:B`; `t2':B`]
    LIFT_TRIV_POWER_DIFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zd:B` (X_CHOOSE_THEN `kd:num`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "D")))) o SPEC `i:num`) THEN
  USE_THEN "e1" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `yn:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "V"))) THEN
  USE_THEN "nt" (MP_TAC o GEN_REWRITE_RULE I [lift_triv]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN `zt:B` (X_CHOOSE_THEN `kt:num`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "G"))))))))))) THEN
  USE_THEN "qt" (MP_TAC o GEN_REWRITE_RULE I [lift_triv]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  SUBGOAL_THEN
   `?kw. ring_mul f (ring_pow f w kw)
           (ring_mul f (ring_pow f j kt) zt) IN (n2:B->bool)`
  (X_CHOOSE_TAC `kw:num`) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_add f
     (ring_mul f (ring_pow f w kd) (ring_mul f g1 yn))
     (ring_mul f (ring_mul f (ring_pow f j kw) (ring_pow f w kt))
        (ring_mul f (ring_mul f (ring_pow f w kw)
                       (ring_mul f (ring_pow f j kt) zt)) u')):B` THEN
  CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:B ring`; `s:B`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    LFT_MEM_TAC;
    LFT_RING_LABELS ["D"; "V"; "G"; "E2"; "E2'"]
     [LFT_JW_THM `kd:num`; LFT_JW_THM `kw:num`; LFT_JW_THM `kt:num`]]);;

(* ========================================================================= *)
(* Section 3. The unit of the special fibre of a bundle with trivial power.  *)
(* ========================================================================= *)

let LIFT_TORSION_UNIT = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j w a1 a2 a12 i
    l1 l1' l2 l2' g1 g1' g2 g2'.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_unit r (ring_of_num r (SUC i)) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (l1,l1',l2,l2') /\
        lift_triv f (h pu) j (a1,a2)
         (ring_span (r,f) h (ring_setpow f l1 (SUC i)),
          ring_span (r,f) h (ring_setpow f l1' (SUC i)),
          ring_span (r,f) h (ring_setpow f l2 (SUC i)),
          ring_span (r,f) h (ring_setpow f l2' (SUC i)))
         (g1,g1',g2,g2')
        ==> ?q1 q1' q2 q2' t1 t1' t2 t2' s u u' b c b' c' z.
              lift_bundle (r,f) h (j,w) (a1,a2) (q1,q1',q2,q2') /\
              lift_triv f (h pu) j (a1,a2) (q1,q1',q2,q2')
                        (t1,t1',t2,t2') /\
              s IN ring_carrier f /\ ~(s = ring_0 f) /\
              ring_span (r,f) h (ring_setpow f q1 (SUC i)) =
              {ring_mul f s x | x |
               x IN ring_span (r,f) h (ring_setpow f l1' (SUC i))} /\
              ring_span (r,f) h (ring_setpow f q2 (SUC i)) =
              {ring_mul f s x | x |
               x IN ring_span (r,f) h (ring_setpow f l2' (SUC i))} /\
              u IN ring_span (r,f) h (ring_setpow f l1' (SUC i)) /\
              ring_pow f t1 (SUC i) = ring_mul f s u /\
              u' IN ring_span (r,f) h (ring_setpow f l2' (SUC i)) /\
              ring_pow f t2 (SUC i) = ring_mul f s u' /\
              ring_mul f u g1 IN a1 /\ b IN a1 /\ c IN a1 /\
              ring_add f (ring_mul f (ring_mul f u g1) b)
                         (ring_mul f (h pu) c) = ring_1 f /\
              ring_mul f u' g2 IN a2 /\ b' IN a2 /\ c' IN a2 /\
              ring_add f (ring_mul f (ring_mul f u' g2) b')
                         (ring_mul f (h pu) c') = ring_1 f /\
              z IN a12 /\
              ring_sub f (ring_mul f u g1) (ring_mul f u' g2) =
              ring_mul f (h pu) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `l1:B->bool`; `l1':B->bool`;
    `l2:B->bool`; `l2':B->bool`; `i:num`] LIFT_BUNDLE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nb") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `SUC i`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l1 (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l1' (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l2 (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l2' (SUC i))`;
    `g1:B`; `g1':B`; `g2:B`; `g2':B`] LIFT_BUNDLE_CORE_ALT) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:B->bool` (X_CHOOSE_THEN `q1':B->bool`
   (X_CHOOSE_THEN `q2:B->bool` (X_CHOOSE_THEN `q2':B->bool`
    (X_CHOOSE_THEN `t1:B` (X_CHOOSE_THEN `t1':B` (X_CHOOSE_THEN `t2:B`
     (X_CHOOSE_THEN `t2':B` (X_CHOOSE_THEN `s:B`
      (CONJUNCTS_THEN2 (LABEL_TAC "qb") (CONJUNCTS_THEN2 (LABEL_TAC "qt")
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")))))))))))))))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_datum]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN `(h:A->B) pu IN a1 /\ h pu IN a2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "qb" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  USE_THEN "nb" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  USE_THEN "qt" (MP_TAC o GEN_REWRITE_RULE I [lift_triv]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ct:B` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ct':B` STRIP_ASSUME_TAC)
         (K ALL_TAC))))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lift_triv] o
    check (fun th -> free_in `g1:B` (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `cg:B` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `cg':B` STRIP_ASSUME_TAC)
         (K ALL_TAC))))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `(h:A->B) pu`;
    `q1:B->bool`; `q1':B->bool`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l1 (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l1' (SUC i))`;
    `t1:B`; `t1':B`; `ct:B`; `g1:B`; `g1':B`; `cg:B`; `s:B`; `i:num`]
    CHART_TORSION_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `b:B`
    (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a2:B->bool`; `(h:A->B) pu`;
    `q2:B->bool`; `q2':B->bool`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l2 (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l2' (SUC i))`;
    `t2:B`; `t2':B`; `ct':B`; `g2:B`; `g2':B`; `cg':B`; `s:B`; `i:num`]
    CHART_TORSION_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':B` (X_CHOOSE_THEN `b':B`
    (X_CHOOSE_THEN `c':B` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l1 (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l1' (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l2 (SUC i))`;
    `ring_span (r,f) (h:A->B) (ring_setpow f l2' (SUC i))`;
    `g1:B`; `g1':B`; `g2:B`; `g2':B`;
    `q1:B->bool`; `q1':B->bool`; `q2:B->bool`; `q2':B->bool`;
    `t1:B`; `t1':B`; `t2:B`; `t2':B`; `s:B`; `u:B`; `u':B`; `i:num`]
    LIFT_TORSION_UNIT_GLUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`q1:B->bool`; `q1':B->bool`; `q2:B->bool`; `q2':B->bool`;
    `t1:B`; `t1':B`; `t2:B`; `t2':B`; `s:B`; `u:B`; `u':B`;
    `b:B`; `c:B`; `b':B`; `c':B`; `z:B`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_glue_saved_interface;;
type_invention_error := mg_g6_dict_glue_saved_tie;;
