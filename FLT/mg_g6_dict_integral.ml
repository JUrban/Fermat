(* ========================================================================= *)
(* A two-chart model over a noetherian ring: the functions of the special    *)
(* fibre are integral over the base.                                         *)
(*                                                                           *)
(* The setting is the datum of FLT/mg_lift_bundle1.ml (a field f over r      *)
(* through h, p = h pu, charts a1, a2 with overlap a12, j in a1, w in a2,    *)
(* j w = 1). A function of the special fibre is given on the first chart by  *)
(* an x in a1 for which some x' in a2 has x - x' in p a12.                   *)
(*                                                                           *)
(* LIFT_SPECIAL_SECTION_SPLIT: for a suitable m every such x is u + p c      *)
(* with c in a1 and u again such an element, with w^m u in a2                *)
(* (LIFT_OVERLAP_SPLIT: a12 = a1 + j^m a2).                                  *)
(* LIFT_SPECIAL_SECTION_INTEGRAL: let rho be a ring homomorphism of the      *)
(* first chart into a ring kp with rho p = 0. Then rho x is integral over r  *)
(* (through rho o h) for every such x. The elements u of the split form an   *)
(* r-submodule tt of {u in a1 | w^m u in a2}, which is a finite r-module by  *)
(* the datum, so tt is one (NOETHERIAN_MODULE_SUBMODULE_FG); these x form a  *)
(* ring, so x tt lies in tt + p a1, and 1 lies in tt + p a1; rho kills p a1, *)
(* and INTEGRAL_ELEMENT_FINITE_MODULE applies to the images of generators    *)
(* of tt.                                                                    *)
(*                                                                           *)
(* The file needs FLT/mg_lift_bundle3.ml and ANT/integral.ml.                *)
(* ========================================================================= *)

let mg_g6_dict_integral_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lift_bundle3.ml";;
type_invention_error := false;;
needs "ANT/integral.ml";;
type_invention_error := mg_g6_dict_integral_saved_tie;;

let mg_g6_dict_integral_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The split of a function of the special fibre.                  *)
(* ========================================================================= *)

let LIFT_SPECIAL_SECTION_SPLIT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12)
        ==> ?m. !x x' y.
                  x IN a1 /\ x' IN a2 /\ y IN a12 /\
                  ring_sub f x x' = ring_mul f (h pu) y
                  ==> ?u c y'. u IN a1 /\
                               ring_mul f (ring_pow f w m) u IN a2 /\
                               c IN a1 /\ y' IN a12 /\
                               ring_sub f u x' = ring_mul f (h pu) y' /\
                               x = ring_add f u (ring_mul f (h pu) c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` (LABEL_TAC "split") o
    MATCH_MP LIFT_OVERLAP_SPLIT) THEN
  LFT_SETUP_TAC THEN EXISTS_TAC `m:num` THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `x':B`; `y:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E")))) THEN
  REMOVE_THEN "split" (MP_TAC o SPECL [`m:num`; `y:B`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `d:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  LFT_JW_TAC `m:num` THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub f x (ring_mul f ((h:A->B) pu) c):B`; `c:B`;
    `ring_mul f (ring_pow f j m) d:B`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    LFT_MEM_AS
     `ring_add f (ring_mul f (ring_pow f w m) x')
                 (ring_mul f ((h:A->B) pu) d)`;
    FIRST_ASSUM ACCEPT_TAC;
    LFT_MEM_TAC;
    LFT_RING_LABELS ["E"] [];
    LFT_RING_WITH []]);;

(* ========================================================================= *)
(* Section 2. Integrality.                                                   *)
(* ========================================================================= *)

let LIFT_SPECIAL_SECTION_INTEGRAL = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 (kp:C ring) (rho:B->C) x x' y.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_homomorphism (subring_generated f a1,kp) rho /\
        rho (h pu) = ring_0 kp /\
        x IN a1 /\ x' IN a2 /\ y IN a12 /\
        ring_sub f x x' = ring_mul f (h pu) y
        ==> integral_element (r,kp) (rho o h) (rho x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rh")
   (CONJUNCTS_THEN2 (LABEL_TAC "rp") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "X"))))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` (LABEL_TAC "sp") o
    MATCH_MP LIFT_SPECIAL_SECTION_SPLIT) THEN
  LFT_SETUP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gd:B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H"))) o SPEC `m:num` o
    check (fun th -> is_forall(concl th) &&
                     is_exists(snd(dest_forall(concl th))))) THEN
  SUBGOAL_THEN
   `(!z. z IN a1 ==> (rho:B->C) z IN ring_carrier kp) /\
    rho (ring_0 f) = ring_0 kp /\ rho (ring_1 f) = ring_1 kp /\
    (!z1 z2. z1 IN a1 /\ z2 IN a1
             ==> rho (ring_add f z1 z2) = ring_add kp (rho z1) (rho z2)) /\
    (!z1 z2. z1 IN a1 /\ z2 IN a1
             ==> rho (ring_mul f z1 z2) = ring_mul kp (rho z1) (rho z2))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "rh" (MP_TAC o REWRITE_RULE
     [ring_homomorphism; CONJUNCT2 SUBRING_GENERATED; SUBSET;
      FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = {u:B | u IN a1 /\ ring_mul f (ring_pow f w m) u IN a2 /\
                ?u' v. u' IN a2 /\ v IN a12 /\
                       ring_sub f u u' = ring_mul f ((h:A->B) pu) v}` THEN
  SUBGOAL_THEN
   `(!u:B. u IN tt
           ==> u IN a1 /\ ring_mul f (ring_pow f w m) u IN a2 /\
               ?u' v. u' IN a2 /\ v IN a12 /\
                      ring_sub f u u' = ring_mul f ((h:A->B) pu) v) /\
    (!u:B. u IN a1 /\ ring_mul f (ring_pow f w m) u IN a2 /\
           (?u' v. u' IN a2 /\ v IN a12 /\
                   ring_sub f u u' = ring_mul f ((h:A->B) pu) v)
           ==> u IN tt)`
  (CONJUNCTS_THEN2 (LABEL_TAC "tti") (LABEL_TAC "ttr")) THENL
   [EXPAND_TAC "tt" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_span (r,f) (h:A->B) tt = tt` (LABEL_TAC "T2") THENL
   [MATCH_MP_TAC RING_SPAN_EQ_SELF THEN EXPAND_TAC "tt" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      LFT_MEM_TAC;
      LFT_MEM_TAC;
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`z1:B`; `z2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `v1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")))))))
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `v2:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")))))))) THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS
         `ring_add f (ring_mul f (ring_pow f w m) z1)
                     (ring_mul f (ring_pow f w m) z2):B`;
        MAP_EVERY EXISTS_TAC [`ring_add f u1 u2:B`; `ring_add f v1 v2:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["e1"; "e2"] []]];
      MAP_EVERY X_GEN_TAC [`c:A`; `z1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `v1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")))))))) THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS
         `ring_mul f ((h:A->B) c) (ring_mul f (ring_pow f w m) z1)`;
        MAP_EVERY EXISTS_TAC
         [`ring_mul f ((h:A->B) c) u1`; `ring_mul f ((h:A->B) c) v1`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["e1"] []]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `gd:B->bool`]
    NOETHERIAN_MODULE_SUBMODULE_FG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `tt:B->bool`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "H" SUBST1_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN
      USE_THEN "tti" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
      SIMP_TAC[];
      USE_THEN "T2" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CS")))) THEN
  SUBGOAL_THEN `!e:B. e IN cs ==> e IN tt` (LABEL_TAC "F1") THENL
   [USE_THEN "CS" (SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e:B. e IN cs ==> e IN a1` (LABEL_TAC "G1") THENL
   [X_GEN_TAC `e:B` THEN DISCH_TAC THEN
    USE_THEN "F1" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "tti" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN tt
          ==> ?cf. (!e. e IN cs ==> cf e IN ring_carrier r) /\
                   z = ring_sum f cs (\e. ring_mul f ((h:A->B) (cf e)) e)`
  (LABEL_TAC "F2") THENL
   [MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `cs:B->bool`]
      RING_SPAN_FINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "CS" SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cf:B->A.
        (!e. e IN cs ==> cf e IN ring_carrier r)
        ==> (rho:B->C) (ring_sum f cs (\e. ring_mul f ((h:A->B) (cf e)) e)) =
            ring_sum kp cs (\e. ring_mul kp (rho (h (cf e))) (rho e))`
  (LABEL_TAC "F3") THENL
   [X_GEN_TAC `cf:B->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!e:B. e IN cs ==> ring_mul f ((h:A->B) (cf e)) e IN a1`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(cf:B->A) e IN ring_carrier r /\ (e:B) IN a1`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; LFT_MEM_TAC];
      ALL_TAC] THEN
    USE_THEN "rh" (MP_TAC o ISPECL
     [`\e:B. ring_mul f ((h:A->B) (cf e)) e`; `cs:B->bool`] o
     MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUM_SUBRING_GENERATED] THEN
    SUBGOAL_THEN
     `{e:B | e IN cs /\ ring_mul f ((h:A->B) (cf e)) e IN a1} = cs`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `e:B` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
       [SIMP_TAC[]; DISCH_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(h:A->B) (cf (e:B)) IN a1 /\ e IN a1` STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z' v:B.
        z IN a1 /\ z' IN a2 /\ v IN a12 /\
        ring_sub f z z' = ring_mul f ((h:A->B) pu) v
        ==> ?cf. (!e. e IN cs ==> cf e IN ring_carrier r) /\
                 (rho:B->C) z =
                 ring_sum kp cs (\e. ring_mul kp (rho (h (cf e))) (rho e))`
  (LABEL_TAC "F4") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Z")))) THEN
    REMOVE_THEN "sp" (MP_TAC o SPECL [`z:B`; `z':B`; `v:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `c:B`
     (X_CHOOSE_THEN `y':B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (LABEL_TAC "U") SUBST1_TAC)))))))) THEN
    SUBGOAL_THEN
     `(rho:B->C) (ring_add f u (ring_mul f ((h:A->B) pu) c)) = rho u`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_mul f ((h:A->B) pu) c IN a1` ASSUME_TAC THENL
       [LFT_MEM_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:B) IN tt` ASSUME_TAC THENL
     [USE_THEN "ttr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`z':B`; `y':B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "F2" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cf:B->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "F3" (MP_TAC o SPEC `cf:B->A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `kp:C ring`; `(rho:B->C) o (h:A->B)`; `(rho:B->C) x`;
    `cs:B->bool`; `rho:B->C`] INTEGRAL_ELEMENT_FINITE_MODULE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated (f:B ring) a1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      USE_THEN "rh" ACCEPT_TAC];
    ASM_SIMP_TAC[];
    X_GEN_TAC `e:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    USE_THEN "F4" (MP_TAC o SPECL
     [`ring_1 f:B`; `ring_1 f:B`; `ring_0 f:B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `cf:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cf:B->A` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `e0:B` THEN DISCH_TAC THEN
    USE_THEN "F1" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "tti" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `u0:B` (X_CHOOSE_THEN `v0:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E0"))))))) THEN
    USE_THEN "F4" (MP_TAC o SPECL
     [`ring_mul f x e0:B`; `ring_mul f x' u0:B`;
      `ring_add f (ring_mul f y e0) (ring_mul f x' v0):B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_MEM_TAC;
        LFT_RING_LABELS ["X"; "E0"] []];
      ASM_SIMP_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `cf:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cf:B->A` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_integral_saved_interface;;
type_invention_error := mg_g6_dict_integral_saved_tie;;
